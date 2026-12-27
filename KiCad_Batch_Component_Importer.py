# SPDX-FileCopyrightText: 2026 The-SMO
# SPDX-License-Identifier: MIT

#version 2.1

"""Import extracted component libraries into a KiCad 10 project.

Run with Python 3.9+ and Tkinter. Select a directory containing extracted
component folders, then select a KiCad project file or enter its directory.
On Windows the interface uses the primary display's DPI to avoid blurry
Windows bitmap scaling there; displays with different scaling may still blur.
The loader searches recursively for Library/Component/KiCADv6 folders with
symbol files and a footprints.pretty directory containing footprint files.
Components sharing a Library folder get separate, uniquely named libraries;
each component must contain exactly one symbol. Value-like library folder names
become the imported symbol's default Value; for example, 10uF stays 10uF and
22.1kOhm becomes 22.1k.
The human-readable metadata index is kept beside this program.

Footprints in the same component folder are presented as candidates, not
proof of compatibility. STEP and WRL models in the component folder are
copied into the project and linked by filename. A single model is attached
to footprints without model links; verify the model and its alignment.
Legacy symbol libraries are not imported.
Select a symbol and footprint to set its library default. Updating already
placed symbols is a separate, confirmed operation on one schematic sheet.
For new imports with exactly three footprints, the second listed candidate is
the initial default; verify it is suitable before using it.
The last selected source and project folders are saved in the metadata file.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
import tkinter as tk
from tkinter import filedialog, messagebox, scrolledtext, ttk


APP_DIR = Path(sys.executable if getattr(sys, 'frozen', False) else __file__).resolve().parent
METADATA_PATH = APP_DIR / 'kicad_component_metadata.json'
METADATA_VERSION = 1


def quoted(value):
    return ('"' + value.replace('\\', '\\\\').replace('"', '\\"')
            .replace('\n', '\\n').replace('\r', '\\r') + '"')


def safe_name(value):
    value = re.sub(r'[^A-Za-z0-9_.+-]', '_', value).strip('._') or 'component'
    if re.fullmatch(r'(?i:CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\..*)?', value):
        value = 'component_' + value
    return value


def unique_name(base, used):
    name = base
    number = 2
    while name.casefold() in used:
        name = f'{base}__{number}'
        number += 1
    used.add(name.casefold())
    return name


def sexpr_children(text, keyword):
    """Return direct-child spans and the root's closing position."""
    pattern = re.compile(r'\(\s*' + re.escape(keyword) + r'(?=\s|\))')
    spans = []
    level = 0
    start = None
    root_end = None
    in_string = False
    escaped = False
    comment = False
    for i, char in enumerate(text):
        if comment:
            if char == '\n':
                comment = False
        elif in_string:
            if escaped:
                escaped = False
            elif char == '\\':
                escaped = True
            elif char == '"':
                in_string = False
        elif char == ';' or (char == '#' and (i == 0 or text[i - 1].isspace())):
            comment = True
        elif char == '"':
            in_string = True
        elif char == '(':
            if level == 0 and root_end is not None:
                raise ValueError('More than one root expression')
            if level == 1 and pattern.match(text, i):
                start = i
            level += 1
        elif char == ')':
            level -= 1
            if level < 0:
                raise ValueError('Unbalanced parentheses')
            if level == 1 and start is not None:
                spans.append((start, i + 1))
                start = None
            if level == 0:
                root_end = i
    if level != 0 or in_string or root_end is None:
        raise ValueError('Incomplete or unbalanced S-expression')
    return spans, root_end


def decode_atom(token):
    if not token.startswith('"'):
        return token
    data = bytearray()
    i = 1
    escapes = {'n': '\n', 'r': '\r', 't': '\t', 'b': '\b',
               'f': '\f', 'v': '\v', 'a': '\a', '\\': '\\', '"': '"'}
    while i < len(token) - 1:
        char = token[i]
        if char != '\\':
            data.extend(char.encode('utf-8'))
            i += 1
            continue
        i += 1
        if i >= len(token) - 1:
            raise ValueError('Incomplete escape in KiCad string')
        char = token[i]
        if char in escapes:
            data.extend(escapes[char].encode('utf-8'))
            i += 1
        elif char == 'x' and re.fullmatch(r'[0-9a-fA-F]{2}', token[i + 1:i + 3]):
            data.append(int(token[i + 1:i + 3], 16))
            i += 3
        elif char in '01234567':
            match = re.match(r'[0-7]{1,3}', token[i:-1])
            number = int(match.group(), 8)
            if number > 255:
                raise ValueError('Invalid octal escape in KiCad string')
            data.append(number)
            i += len(match.group())
        else:
            raise ValueError(f'Unsupported escape in KiCad string: \\{char}')
    try:
        return data.decode('utf-8')
    except UnicodeDecodeError as exc:
        raise ValueError('Invalid UTF-8 escape in KiCad string') from exc


def head_atoms(expression, keyword, count):
    match = re.match(r'\s*(?:(?:;|#)[^\n]*(?:\n|$)\s*)*\(\s*([^\s()]+)', expression)
    if not match or match.group(1) != keyword:
        raise ValueError(f'Expected a {keyword} expression')
    atoms = []
    i = match.end()
    for _ in range(count):
        while i < len(expression):
            if expression[i].isspace():
                i += 1
            elif expression[i] in ';#':
                newline = expression.find('\n', i)
                i = len(expression) if newline == -1 else newline + 1
            else:
                break
        start = i
        if i >= len(expression) or expression[i] in '()':
            raise ValueError(f'Missing value in {keyword} expression')
        if expression[i] == '"':
            i += 1
            escaped = False
            while i < len(expression):
                char = expression[i]
                i += 1
                if escaped:
                    escaped = False
                elif char == '\\':
                    escaped = True
                elif char == '"':
                    break
            else:
                raise ValueError(f'Unterminated string in {keyword} expression')
        else:
            while i < len(expression) and not expression[i].isspace() and expression[i] not in '()':
                i += 1
        token = expression[start:i]
        atoms.append((decode_atom(token), start, i, token.startswith('"')))
    return atoms


def root_keyword(text):
    match = re.match(r'\s*(?:(?:;|#)[^\n]*(?:\n|$)\s*)*\(\s*([^\s()]+)', text)
    if not match:
        raise ValueError('Missing S-expression root')
    return match.group(1)


def direct_value(expression, keyword):
    spans, _ = sexpr_children(expression, keyword)
    if len(spans) > 1:
        raise ValueError(f'Multiple {keyword} expressions found')
    if not spans:
        return None
    start, end = spans[0]
    return head_atoms(expression[start:end], keyword, 1)[0][0]


def symbol_property(symbol, name):
    spans, _ = sexpr_children(symbol, 'property')
    found = None
    for start, end in spans:
        prop = symbol[start:end]
        first = head_atoms(prop, 'property', 1)[0]
        offset = 1 if first[0] == 'private' and not first[3] else 0
        atoms = head_atoms(prop, 'property', offset + 2)
        if atoms[offset][0] == name:
            if found is not None:
                raise ValueError(f'Symbol has multiple {name} properties')
            value = atoms[offset + 1]
            found = (value[0], start + value[1], start + value[2])
    return found


def footprint_property(symbol):
    return symbol_property(symbol, 'Footprint')


def set_symbol_value(symbol, value):
    prop = symbol_property(symbol, 'Value')
    if prop is not None:
        return symbol[:prop[1]] + quoted(value) + symbol[prop[2]:]
    units, end = sexpr_children(symbol, 'symbol')
    position = units[0][0] if units else end
    field = f'(property "Value" {quoted(value)} (at 0 0 0) (effects (font (size 1.27 1.27))))\n    '
    return symbol[:position] + field + symbol[position:]


def component_value(name):
    if not re.fullmatch(
        r'(?:(?:\d+(?:\.\d+)?|\.\d+)\s*(?:[pPnNuUmMkKgGµμ])?'
        r'(?:[FfHhVvAaWw]|(?i:ohms?|hz)|Ω)|'
        r'\d+(?:[RrKkMmGgPpNnUuµμ]\d*|[.,]\d+[pPnNuUmMkKgGµμ]))', name
    ):
        return None
    return re.sub(r'\s*(?:ohms?|Ω)$', '', name, flags=re.IGNORECASE)


def set_footprint(symbol, reference, version):
    prop = footprint_property(symbol)
    if prop is not None:
        return symbol[:prop[1]] + quoted(reference) + symbol[prop[2]:]
    units, end = sexpr_children(symbol, 'symbol')
    position = units[0][0] if units else end
    if version >= 20251024:
        style = '(hide yes) (effects (font (size 1.27 1.27)))'
    else:
        style = '(effects (font (size 1.27 1.27)) hide)'
    field = f'(property "Footprint" {quoted(reference)} (at 0 0 0) {style})\n    '
    return symbol[:position] + field + symbol[position:]


def read_snapshot(path):
    try:
        return path.read_bytes()
    except FileNotFoundError:
        return None


def load_metadata():
    raw = read_snapshot(METADATA_PATH)
    if raw is None:
        return {'version': METADATA_VERSION, 'projects': {}}, None
    try:
        data = json.loads(raw.decode('utf-8-sig'))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError(f'Cannot read metadata file {METADATA_PATH}: {exc}') from exc
    if (not isinstance(data, dict) or data.get('version') != METADATA_VERSION
            or not isinstance(data.get('projects'), dict)):
        raise ValueError(f'Unsupported or invalid metadata file: {METADATA_PATH}')
    recent = data.get('recent_folders', {})
    if (not isinstance(recent, dict)
            or any(not isinstance(recent.get(key, ''), str) for key in ('source', 'project'))):
        raise ValueError(f'Invalid recent folders in metadata file: {METADATA_PATH}')
    for project in data['projects'].values():
        if not isinstance(project, dict) or not isinstance(project.get('components'), list):
            raise ValueError(f'Invalid project entry in metadata file: {METADATA_PATH}')
        for component in project['components']:
            if (not isinstance(component, dict) or not isinstance(component.get('name'), str)
                    or not isinstance(component.get('symbols'), list)
                    or not isinstance(component.get('footprints'), list)):
                raise ValueError(f'Invalid component entry in metadata file: {METADATA_PATH}')
            if ('source_path' in component and not isinstance(component['source_path'], str)
                    or 'source_files' in component
                    and (not isinstance(component['source_files'], list)
                         or not all(isinstance(item, str) for item in component['source_files']))):
                raise ValueError(f'Invalid source entry in metadata file: {METADATA_PATH}')
            for footprint in component['footprints']:
                if not isinstance(footprint, dict) or not isinstance(footprint.get('reference'), str):
                    raise ValueError(f'Invalid footprint entry in metadata file: {METADATA_PATH}')
            models = component.get('models', [])
            if (not isinstance(models, list)
                    or any(not isinstance(model, dict)
                           or not isinstance(model.get('name'), str)
                           or not isinstance(model.get('source_file'), str) for model in models)):
                raise ValueError(f'Invalid 3D model entry in metadata file: {METADATA_PATH}')
            for symbol in component['symbols']:
                if (not isinstance(symbol, dict) or not isinstance(symbol.get('reference'), str)
                        or not isinstance(symbol.get('footprints'), list)
                        or not all(isinstance(item, str) for item in symbol['footprints'])
                        or not isinstance(symbol.get('default_footprint'), str)):
                    raise ValueError(f'Invalid symbol entry in metadata file: {METADATA_PATH}')
    return data, raw


def project_key(project):
    return os.path.normcase(str(project.resolve()))


def prepare_table(path, root, entries):
    original = read_snapshot(path)
    if original is None:
        text = f'({root}\n  (version 7)\n)\n'
    else:
        try:
            text = original.decode('utf-8-sig')
        except UnicodeDecodeError as exc:
            raise ValueError(f'Invalid UTF-8 in library table {path}') from exc
    if root_keyword(text) != root:
        raise ValueError(f'Invalid library table: {path}')
    spans, end = sexpr_children(text, 'lib')
    existing = {}
    for start, stop in spans:
        entry = text[start:stop]
        nickname = direct_value(entry, 'name')
        uri = direct_value(entry, 'uri')
        if not nickname or uri is None:
            raise ValueError(f'Invalid library entry in {path}')
        key = nickname.casefold()
        if key in existing:
            raise ValueError(f'Duplicate library nickname {nickname} in {path}')
        existing[key] = (nickname, uri)
    additions = []
    for nickname, uri in entries:
        key = nickname.casefold()
        if key in existing:
            if existing[key] != (nickname, uri):
                raise ValueError(f'Library nickname {nickname} already points elsewhere in {path}')
            continue
        existing[key] = (nickname, uri)
        additions.append(
            f'  (lib (name {quoted(nickname)})(type "KiCad")'
            f'(uri {quoted(uri)})(options "")(descr ""))\n'
        )
    if additions:
        text = text[:end] + ''.join(additions) + text[end:]
    return original, text.encode('utf-8')


def write_atomic(path, data):
    descriptor, temporary = tempfile.mkstemp(prefix='.' + path.name + '.', suffix='.tmp', dir=path.parent)
    try:
        with os.fdopen(descriptor, 'wb') as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def save_recent_folders(source, project):
    metadata, before = load_metadata()
    previous = metadata.get('recent_folders', {})
    recent = previous.copy()
    invalid = []
    for key, value in (('source', source.strip()), ('project', project.strip())):
        if not value:
            recent.pop(key, None)
        elif Path(value).is_dir():
            recent[key] = str(Path(value).resolve())
        else:
            invalid.append(key)
    if recent != previous:
        metadata['recent_folders'] = recent
        after = (json.dumps(metadata, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
        if read_snapshot(METADATA_PATH) != before:
            raise ValueError('Metadata changed while saving folders; retry.')
        write_atomic(METADATA_PATH, after)
    return invalid


def commit_import(target, footprint_dir, files, updates, model_dir=None):
    created_dirs = []
    created_files = []
    changed = []
    try:
        if not target.exists():
            target.mkdir()
            created_dirs.append(target)
        if footprint_dir is not None:
            footprint_dir.mkdir()
            created_dirs.append(footprint_dir)
        if model_dir is not None:
            model_dir.mkdir()
            created_dirs.append(model_dir)
        for path, data in files:
            with path.open('xb') as stream:
                created_files.append((path, data))
                stream.write(data)
        for path, before, after in updates:
            if read_snapshot(path) != before:
                raise ValueError(f'File changed during import; retry: {path}')
            if before != after:
                write_atomic(path, after)
                changed.append((path, before, after))
    except Exception as exc:
        errors = []
        for path, before, after in reversed(changed):
            try:
                if read_snapshot(path) != after:
                    raise OSError('file changed after it was written')
                if before is None:
                    path.unlink()
                else:
                    write_atomic(path, before)
            except OSError as rollback_error:
                errors.append(f'{path}: {rollback_error}')
        if not errors:
            for path, expected in reversed(created_files):
                try:
                    if read_snapshot(path) != expected:
                        raise OSError('file changed or was only partially written')
                    path.unlink()
                except OSError as rollback_error:
                    errors.append(f'{path}: {rollback_error}')
            for directory in reversed(created_dirs):
                try:
                    directory.rmdir()
                except OSError as rollback_error:
                    errors.append(f'{directory}: {rollback_error}')
        if errors:
            raise RuntimeError(f'{exc}; rollback incomplete: {"; ".join(errors)}') from exc
        raise


def find_default(reference, footprints):
    if not reference:
        return None
    parts = reference.rsplit(':', 1)
    short_name = parts[-1].casefold()
    matches = [fp for fp in footprints if short_name in fp['aliases']]
    if len(matches) > 1 and len(parts) == 2:
        library = parts[0].casefold()
        in_library = [fp for fp in matches if fp['source_library'].casefold() == library]
        if len(in_library) == 1:
            matches = in_library
    return matches[0]['reference'] if len(matches) == 1 else None


def find_kicad_cli():
    cli = shutil.which('kicad-cli')
    if cli or sys.platform != 'win32':
        return cli
    import winreg

    candidates = []
    registry_path = r'Software\Microsoft\Windows\CurrentVersion\Uninstall'
    for root in (winreg.HKEY_CURRENT_USER, winreg.HKEY_LOCAL_MACHINE):
        for view in (winreg.KEY_WOW64_64KEY, winreg.KEY_WOW64_32KEY):
            try:
                parent = winreg.OpenKey(root, registry_path, 0, winreg.KEY_READ | view)
            except FileNotFoundError:
                continue
            with parent:
                for index in range(winreg.QueryInfoKey(parent)[0]):
                    try:
                        with winreg.OpenKey(parent, winreg.EnumKey(parent, index)) as entry:
                            display = winreg.QueryValueEx(entry, 'DisplayName')[0]
                            if not isinstance(display, str) or not display.lower().startswith('kicad'):
                                continue
                            location = winreg.QueryValueEx(entry, 'InstallLocation')[0]
                            try:
                                version = winreg.QueryValueEx(entry, 'DisplayVersion')[0]
                            except FileNotFoundError:
                                version = ''
                    except FileNotFoundError:
                        continue
                    if isinstance(location, str) and location:
                        candidate = Path(location) / 'bin' / 'kicad-cli.exe'
                        if candidate.is_file():
                            is_kicad_10 = str(version).startswith('10.') or '10.0' in display
                            candidates.append((not is_kicad_10, str(candidate)))
    return min(candidates)[1] if candidates else None


def is_legacy_symbol(path, folder):
    if path.suffix.lower() != '.lib':
        return False
    with path.open('rb') as stream:
        header = stream.read(256).lstrip(b'\xef\xbb\xbf \t\r\n')
    return header.startswith(b'EESchema-LIBRARY') or 'kicad' in str(path.relative_to(folder)).lower()


def discover_components(parent, log):
    def scan_error(exc):
        raise OSError(f'Cannot scan source folder {exc.filename}: {exc.strerror}') from exc

    groups = []
    for directory, subdirs, names in os.walk(parent, onerror=scan_error):
        subdirs[:] = [name for name in subdirs
                      if name != '__MACOSX' and not name.startswith('._')]
        kicad = Path(directory)
        if kicad.name != 'KiCADv6':
            continue
        component = kicad.parent
        symbols = sorted((kicad / name for name in names
                          if not name.startswith('._') and Path(name).suffix.lower() == '.kicad_sym'),
                         key=lambda path: path.name.casefold())
        footprint_folder = kicad / 'footprints.pretty'
        try:
            footprints = sorted((path for path in footprint_folder.iterdir()
                                 if path.is_file() and not path.name.startswith('._')
                                 and path.suffix.lower() == '.kicad_mod'),
                                key=lambda path: path.name.casefold()) if footprint_folder.is_dir() else []
            if len(symbols) != 1 or not footprints:
                log(f'SKIP {component}: expected one .kicad_sym file and at least one '
                    'footprints.pretty/.kicad_mod file.')
                continue
            text = symbols[0].read_text(encoding='utf-8-sig')
            if root_keyword(text) != 'kicad_symbol_lib':
                raise ValueError('not a KiCad symbol library')
            spans, _ = sexpr_children(text, 'symbol')
            if len(spans) != 1:
                log(f'SKIP {component}: expected exactly one symbol, found {len(spans)}.')
                continue
            models = sorted((path for path in component.iterdir()
                             if path.is_file() and not path.name.startswith('._')
                             and path.suffix.lower() in ('.step', '.stp', '.wrl')),
                            key=lambda path: path.name.casefold())
        except (OSError, UnicodeError, ValueError) as exc:
            log(f'SKIP {component}: {exc}')
            continue
        groups.append((component, symbols + footprints + models))
    if not groups:
        raise ValueError('No components found with Library/Component/KiCADv6 containing '
                         'one symbol and footprints.pretty with footprint files')
    return sorted(groups, key=lambda group: str(group[0]).casefold())


def read_symbol_libraries(folder, modern, legacy, log):
    if modern:
        if legacy:
            log(f'  {folder.name}: using modern symbol libraries; legacy copies were not converted.')
        return [(path, path.read_text(encoding='utf-8-sig')) for path in modern]
    if not legacy:
        return []
    cli = find_kicad_cli()
    if not cli:
        raise ValueError('Legacy .lib found: install KiCad, add kicad-cli to PATH, or convert it first')
    libraries = []
    with tempfile.TemporaryDirectory() as temporary:
        for number, path in enumerate(legacy):
            output = Path(temporary) / f'converted_{number}.kicad_sym'
            result = subprocess.run(
                [cli, 'sym', 'upgrade', '-o', str(output), str(path)],
                capture_output=True, text=True, errors='replace', timeout=120,
            )
            if result.returncode or not output.is_file():
                detail = (result.stderr or result.stdout).strip()
                raise ValueError(f'Could not convert {path.name}: {detail or "no output produced"}')
            libraries.append((path, output.read_text(encoding='utf-8-sig')))
    return libraries


def prepare_models(folder, paths):
    models = []
    used = {}
    for path in paths:
        extension = path.suffix.lower()
        stem = unique_name(safe_name(path.stem), used.setdefault(extension, set()))
        name = stem + extension
        models.append({
            'name': name,
            'source_file': str(path.relative_to(folder)),
            'source_name': path.name,
            'content': path.read_bytes(),
        })
    return models


def link_models(text, models, nickname, label, log):
    if not models:
        return text
    by_name = {}
    for model in models:
        by_name.setdefault(model['source_name'].casefold(), []).append(model)
    spans, end = sexpr_children(text, 'model')
    if not spans:
        if len(models) != 1:
            log(f'  {label}: multiple 3D models and no model link; select one in KiCad.')
            return text
        reference = f'${{KIPRJMOD}}/ImportedComponents/{nickname}.3dshapes/{models[0]["name"]}'
        field = (f'  (model {quoted(reference)}\n'
                 '    (offset (xyz 0 0 0))\n'
                 '    (scale (xyz 1 1 1))\n'
                 '    (rotate (xyz 0 0 0))\n'
                 '  )\n')
        log(f'  {label}: attached the only 3D model; verify its alignment.')
        return text[:end] + field + text[end:]
    for start, stop in reversed(spans):
        block = text[start:stop]
        reference, atom_start, atom_end, _ = head_atoms(block, 'model', 1)[0]
        filename = re.split(r'[/\\]', reference)[-1]
        matches = by_name.get(filename.casefold(), [])
        if len(matches) != 1:
            log(f'  {label}: 3D model link {reference!r} did not match one local file; left unchanged.')
            continue
        new_reference = f'${{KIPRJMOD}}/ImportedComponents/{nickname}.3dshapes/{matches[0]["name"]}'
        block = block[:atom_start] + quoted(new_reference) + block[atom_end:]
        text = text[:start] + block + text[stop:]
    return text


def prepare_footprints(folder, paths, nickname, log, models=()):
    footprints = []
    used = set()
    for path in paths:
        text = path.read_text(encoding='utf-8-sig')
        keyword = root_keyword(text)
        if keyword not in ('footprint', 'module'):
            raise ValueError(f'Unsupported footprint format: {path.relative_to(folder)}')
        sexpr_children(text, 'pad')
        original, start, end, _ = head_atoms(text, keyword, 1)[0]
        if not original:
            raise ValueError(f'Empty footprint name: {path.relative_to(folder)}')
        base = safe_name(original)
        name = unique_name(base, used)
        if name != original:
            log(f'  {folder.name}: footprint {original!r} will be saved as {name!r}.')
        text = text[:start] + quoted(name) + text[end:]
        text = link_models(text, models, nickname, str(path.relative_to(folder)), log)
        parent = path.parent.name
        source_library = parent[:-7] if parent.lower().endswith('.pretty') else ''
        footprints.append({
            'name': name,
            'reference': f'{nickname}:{name}',
            'original_name': original,
            'source_file': str(path.relative_to(folder)),
            'source_library': source_library,
            'aliases': {original.casefold(), path.stem.casefold(), base.casefold()},
            'content': text.encode('utf-8'),
        })
    return footprints


def rename_symbol(block, name):
    old, start, end, _ = head_atoms(block, 'symbol', 1)[0]
    units, _ = sexpr_children(block, 'symbol')
    for unit_start, unit_end in reversed(units):
        unit = block[unit_start:unit_end]
        unit_name, atom_start, atom_end, _ = head_atoms(unit, 'symbol', 1)[0]
        if not unit_name.startswith(old + '_'):
            raise ValueError(f'Symbol unit {unit_name!r} does not match symbol {old!r}')
        unit = unit[:atom_start] + quoted(name + unit_name[len(old):]) + unit[atom_end:]
        block = block[:unit_start] + unit + block[unit_end:]
    return block[:start] + quoted(name) + block[end:]


def prepare_symbols(folder, libraries, nickname, footprints, log):
    if len(libraries) != 1:
        raise ValueError('Expected exactly one symbol library per component')
    prepared = []
    used_nicknames = set()
    total_symbols = 0
    for path, source in libraries:
        if root_keyword(source) != 'kicad_symbol_lib':
            raise ValueError(f'Not a modern KiCad symbol library: {path.relative_to(folder)}')
        spans, _ = sexpr_children(source, 'symbol')
        if len(spans) != 1:
            raise ValueError(f'Expected exactly one symbol in {path.relative_to(folder)}; '
                             f'found {len(spans)}')
        version_text = direct_value(source, 'version')
        try:
            version = int(version_text)
        except (TypeError, ValueError) as exc:
            raise ValueError(f'Invalid symbol library version: {path.relative_to(folder)}') from exc
        base = nickname if len(libraries) == 1 else f'{nickname}__{safe_name(path.stem)}'
        lib_name = unique_name(base, used_nicknames)
        records = []
        names = set()
        for start, end in spans:
            block = source[start:end]
            symbol_name = folder.name
            if not symbol_name or ':' in symbol_name or any(ord(char) < 32 for char in symbol_name):
                raise ValueError(f'Invalid KiCad symbol name in {path.relative_to(folder)}: {symbol_name!r}')
            if symbol_name in names:
                raise ValueError(f'Duplicate symbol {symbol_name!r} in {path.relative_to(folder)}')
            names.add(symbol_name)
            block = rename_symbol(block, symbol_name)
            value = component_value(folder.parent.name)
            if value is not None:
                block = set_symbol_value(block, value)
            prop = footprint_property(block)
            records.append({
                'name': symbol_name,
                'reference': f'{lib_name}:{symbol_name}',
                'source_library': str(path.relative_to(folder)),
                'source_default': prop[0] if prop else None,
                'own_default': prop[0] if prop else None,
                'extends': direct_value(block, 'extends'),
                'block': block,
                'span': (start, end),
            })
        total_symbols += len(records)
        prepared.append({'name': lib_name, 'source': source, 'version': version, 'records': records})

    references = [footprint['reference'] for footprint in footprints]
    output = []
    symbol_metadata = []
    for library in prepared:
        records = library['records']
        for record in records:
            if len(footprints) == 3:
                linked = footprints[1]['reference']
                log(f'  {record["reference"]}: selected second of three footprints '
                    f'as the initial default: {linked}. Verify compatibility.')
            else:
                linked = find_default(record['own_default'], footprints)
                if (linked is None and not record['own_default']
                        and len(footprints) == 1 and total_symbols == 1
                        and not record['extends']):
                    linked = footprints[0]['reference']
            if linked is not None:
                record['block'] = set_footprint(record['block'], linked, library['version'])
                record['own_default'] = linked
            elif record['own_default'] and footprints:
                log(f'  {record["reference"]}: existing default {record["own_default"]!r} '
                    'did not identify one imported footprint; left unchanged.')
            elif not record['extends'] and len(footprints) > 1:
                log(f'  {record["reference"]}: no default selected; choose a candidate in KiCad.')

        by_name = {record['name']: record for record in records}

        def effective_default(record, seen):
            if record['own_default'] is not None:
                return record['own_default']
            if not record['extends'] or record['extends'] not in by_name:
                return ''
            if record['name'] in seen:
                raise ValueError(f'Circular symbol inheritance in {library["name"]}')
            return effective_default(by_name[record['extends']], seen | {record['name']})

        source = library['source']
        for record in reversed(records):
            start, end = record['span']
            source = source[:start] + record['block'] + source[end:]
        generators, _ = sexpr_children(source, 'generator')
        if generators:
            start, end = generators[0]
            source = source[:start] + '(generator "kicad_batch_importer")' + source[end:]
        output.append((library['name'], source.encode('utf-8')))
        for record in records:
            symbol_metadata.append({
                'name': record['name'],
                'reference': record['reference'],
                'source_library': record['source_library'],
                'source_default_footprint': record['source_default'],
                'default_footprint': effective_default(record, set()),
                'footprints': references.copy(),
            })
    return output, symbol_metadata


def possible_legacy_overlap(component, source_files):
    source_folder = component.get('source_folder')
    if not isinstance(source_folder, str) or not source_folder:
        return False
    relative_paths = ([item.get('source_library') for item in component['symbols']]
                      + [item.get('source_file') for item in component['footprints']])
    source_parts = [tuple(os.path.normcase(part) for part in Path(path).parts)
                    for path in source_files]
    for relative in relative_paths:
        if not isinstance(relative, str) or not relative:
            continue
        suffix = tuple(os.path.normcase(part) for part in (Path(source_folder) / relative).parts)
        if any(len(parts) >= len(suffix) and parts[-len(suffix):] == suffix for parts in source_parts):
            return True
    return False


def import_part(folder, project, log, paths=None):
    if paths is None:
        groups = discover_components(folder, log)
        if len(groups) != 1 or groups[0][0] != folder:
            raise ValueError('Expected one component folder containing KiCADv6')
        paths = groups[0][1]
    paths = sorted(paths, key=lambda path: str(path.relative_to(folder)).casefold())
    modern = [path for path in paths if path.suffix.lower() == '.kicad_sym']
    fp_paths = [path for path in paths if path.suffix.lower() == '.kicad_mod']
    model_paths = [path for path in paths if path.suffix.lower() in ('.step', '.stp', '.wrl')]
    kicad = folder / 'KiCADv6'
    if (len(modern) != 1 or not fp_paths or len(paths) != len(modern) + len(fp_paths) + len(model_paths)
            or modern[0].parent != kicad
            or any(path.parent != kicad / 'footprints.pretty' for path in fp_paths)
            or any(path.parent != folder for path in model_paths)):
        raise ValueError('Expected one KiCADv6 symbol library and footprints in footprints.pretty')

    metadata, metadata_before = load_metadata()
    key = project_key(project)
    project_metadata = metadata['projects'].setdefault(
        key, {'path': str(project.resolve()), 'components': []}
    )
    source_files = [str(path.resolve()) for path in modern + fp_paths + model_paths]
    source_keys = {project_key(Path(path)) for path in source_files}
    components = project_metadata['components']
    for component in components:
        previous = {project_key(Path(path)) for path in component.get('source_files', [])}
        if source_keys.intersection(previous):
            if source_keys - previous:
                raise ValueError(f'Source overlaps {component["name"]}; new files were not imported '
                                 'because existing libraries are not overwritten')
            raise ValueError(f'Source already imported as {component["name"]}; '
                             'existing library left untouched')
        if not previous and possible_legacy_overlap(component, source_files):
            raise ValueError(f'Possible match in older metadata for {component["name"]}; '
                             'existing library left untouched')
    base = safe_name(folder.parent.name)
    used = {item['name'].casefold() for item in components}
    if base.casefold() in used:
        previous = next(item for item in components if item['name'].casefold() == base.casefold())
        if not previous.get('source_files'):
            raise ValueError(f'{base} is already in older metadata; existing import left untouched')
        name = unique_name(base, used)
        log(f'  {folder.name}: library name already in use; importing as {name}.')
    else:
        name = base

    target = project / 'ImportedComponents'
    fp_dir = target / f'{name}.pretty' if fp_paths else None
    model_dir = target / f'{name}.3dshapes' if model_paths else None
    if fp_dir is not None and fp_dir.exists():
        raise ValueError(f'Footprint library already exists: {fp_dir}')
    if model_dir is not None and model_dir.exists():
        raise ValueError(f'3D model directory already exists: {model_dir}')
    libraries = read_symbol_libraries(folder, modern, [], log)
    models = prepare_models(folder, model_paths)
    footprints = prepare_footprints(folder, fp_paths, name, log, models)
    symbol_files, symbols = prepare_symbols(folder, libraries, name, footprints, log)
    if len(symbols) > 1 and len(footprints) > 1:
        log(f'  {name}: multiple symbols share this folder; footprint candidates may not '
            'match every symbol. Verify them in KiCad.')
    for lib_name, _ in symbol_files:
        if (target / f'{lib_name}.kicad_sym').exists():
            raise ValueError(f'Symbol library already exists: {lib_name}.kicad_sym')

    files = []
    if fp_dir is not None:
        files.extend((fp_dir / f'{fp["name"]}.kicad_mod', fp['content']) for fp in footprints)
    if model_dir is not None:
        files.extend((model_dir / model['name'], model['content']) for model in models)
    files.extend((target / f'{lib_name}.kicad_sym', text) for lib_name, text in symbol_files)
    updates = []
    if symbol_files:
        table = project / 'sym-lib-table'
        entries = [
            (lib_name, f'${{KIPRJMOD}}/ImportedComponents/{lib_name}.kicad_sym')
            for lib_name, _ in symbol_files
        ]
        before, after = prepare_table(table, 'sym_lib_table', entries)
        updates.append((table, before, after))
    if fp_dir is not None:
        table = project / 'fp-lib-table'
        before, after = prepare_table(
            table, 'fp_lib_table', [(name, f'${{KIPRJMOD}}/ImportedComponents/{name}.pretty')]
        )
        updates.append((table, before, after))

    project_metadata['components'].append({
        'name': name,
        'source_folder': folder.name,
        'source_path': str(folder.resolve()),
        'source_files': source_files,
        'association': 'Footprints are candidates from the same component folder; verify compatibility.',
        'symbols': symbols,
        'footprints': [
            {key: fp[key] for key in ('name', 'reference', 'original_name', 'source_file')}
            for fp in footprints
        ],
        'models': [{key: model[key] for key in ('name', 'source_file')} for model in models],
    })
    metadata_after = (json.dumps(metadata, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
    updates.append((METADATA_PATH, metadata_before, metadata_after))
    commit_import(target, fp_dir, files, updates, model_dir)
    log(f'OK  {name}: imported {len(symbols)} symbol(s), {len(footprints)} footprint(s), '
        f'and {len(models)} 3D model(s).')


def process_all(parent, project, log):
    parent, project = parent.resolve(), project.resolve()
    if not list(project.glob('*.kicad_pro')):
        raise ValueError('Destination must be a KiCad project folder containing a .kicad_pro file')
    if project == parent or parent in project.parents:
        raise ValueError('Choose a destination outside the source component directory')
    load_metadata()
    groups = discover_components(parent, log)
    log(f'Detected {len(groups)} component group(s) in the source folder.')
    count = 0
    for folder, paths in groups:
        try:
            import_part(folder, project, log, paths)
            count += 1
        except Exception as exc:
            label = (str(folder.relative_to(parent)) if parent in folder.parents
                     else str(folder))
            log(f'SKIP {label}: {exc}')
    log(f'\nFinished: {count} of {len(groups)} component group(s) imported. '
        'Verify footprint compatibility and pin/pad numbering in KiCad.')


def check_kicad_locks(project, *paths):
    locks = list(project.glob('~*.kicad_pro.lck'))
    locks.extend(path.parent / f'~{path.name}.lck' for path in paths)
    active = [path for path in locks if path.exists()]
    if active:
        raise ValueError(f'KiCad lock file found: {active[0]}. Close the project or editor before continuing.')


def selected_import(project, component_name, symbol_reference, footprint_reference, displayed=None):
    project = project.resolve()
    metadata, before = load_metadata()
    saved = metadata['projects'].get(project_key(project))
    components = [] if saved is None else [part for part in saved['components'] if part['name'] == component_name]
    if len(components) != 1 or (displayed is not None and components[0] != displayed):
        raise ValueError('The selected component has changed. Reload the project and try again.')
    component = components[0]
    symbols = [item for item in component['symbols'] if item['reference'] == symbol_reference]
    if len(symbols) != 1 or footprint_reference not in symbols[0]['footprints']:
        raise ValueError('Select a symbol and one of its listed footprint candidates.')
    if not any(item['reference'] == footprint_reference for item in component['footprints']):
        raise ValueError('The selected footprint is missing from component metadata.')
    lib_name, sep, symbol_name = symbol_reference.partition(':')
    fp_lib, fp_sep, fp_name = footprint_reference.partition(':')
    if (not sep or not symbol_name or safe_name(lib_name) != lib_name
            or not fp_sep or not fp_name or safe_name(fp_name) != fp_name
            or fp_lib != component_name or safe_name(component_name) != component_name
            or (lib_name != component_name and not lib_name.startswith(component_name + '__'))):
        raise ValueError('Invalid library reference in metadata.')
    target = project / 'ImportedComponents'
    sym_file = target / f'{lib_name}.kicad_sym'
    fp_dir = target / f'{fp_lib}.pretty'
    fp_file = fp_dir / f'{fp_name}.kicad_mod'
    for path in (target, sym_file, fp_dir, fp_file):
        if path.is_symlink() or getattr(path, 'is_junction', lambda: False)():
            raise ValueError(f'Library path is a link: {path}')
    if (not sym_file.is_file() or not fp_file.is_file()
            or target.resolve().parent != project
            or sym_file.resolve().parent != target.resolve()
            or fp_dir.resolve().parent != target.resolve()
            or fp_file.resolve().parent != fp_dir.resolve()):
        raise ValueError('The selected project library or footprint is missing or outside the project.')
    removal_table(project / 'sym-lib-table', 'sym_lib_table',
                  [(lib_name, f'${{KIPRJMOD}}/ImportedComponents/{lib_name}.kicad_sym')])
    removal_table(project / 'fp-lib-table', 'fp_lib_table',
                  [(fp_lib, f'${{KIPRJMOD}}/ImportedComponents/{fp_lib}.pretty')])
    return metadata, before, component, sym_file, symbol_name


def write_existing_updates(updates):
    changed = []
    try:
        for path, before, after in updates:
            if read_snapshot(path) != before:
                raise ValueError(f'File changed during the operation; reload and retry: {path}')
            if before != after:
                write_atomic(path, after)
                changed.append((path, before, after))
    except Exception as exc:
        errors = []
        for path, before, after in reversed(changed):
            try:
                if read_snapshot(path) != after:
                    raise OSError('file changed after it was written')
                write_atomic(path, before)
            except OSError as rollback_error:
                errors.append(f'{path}: {rollback_error}')
        if errors:
            raise RuntimeError(f'{exc}; rollback incomplete: {"; ".join(errors)}') from exc
        raise


def set_primary_footprint(project, component_name, symbol_reference, footprint_reference, displayed=None):
    project = project.resolve()
    metadata, metadata_before, component, sym_file, symbol_name = selected_import(
        project, component_name, symbol_reference, footprint_reference, displayed
    )
    check_kicad_locks(project, sym_file)
    before = sym_file.read_bytes()
    text = before.decode('utf-8-sig')
    if root_keyword(text) != 'kicad_symbol_lib':
        raise ValueError(f'Invalid symbol library: {sym_file}')
    try:
        version = int(direct_value(text, 'version'))
    except (TypeError, ValueError) as exc:
        raise ValueError(f'Invalid symbol library version: {sym_file}') from exc
    spans, _ = sexpr_children(text, 'symbol')
    records = {}
    for start, end in spans:
        block = text[start:end]
        name = head_atoms(block, 'symbol', 1)[0][0]
        if name in records:
            raise ValueError(f'Duplicate symbol {name} in {sym_file}')
        records[name] = (start, end, block)
    if symbol_name not in records:
        raise ValueError(f'Symbol {symbol_name} is missing from {sym_file}')
    start, end, block = records[symbol_name]
    block = set_footprint(block, footprint_reference, version)
    records[symbol_name] = (start, end, block)
    new_text = text[:start] + block + text[end:]

    def effective(name, seen):
        if name in seen:
            raise ValueError(f'Circular symbol inheritance in {sym_file}')
        prop = footprint_property(records[name][2])
        if prop is not None:
            return prop[0]
        parent = direct_value(records[name][2], 'extends')
        return effective(parent, seen | {name}) if parent in records else ''

    lib_name = symbol_reference.split(':', 1)[0]
    for part in metadata['projects'][project_key(project)]['components']:
        for symbol in part['symbols']:
            nickname, _, name = symbol['reference'].partition(':')
            if nickname == lib_name:
                if name not in records:
                    raise ValueError(f'Symbol {name} is missing from {sym_file}')
                symbol['default_footprint'] = effective(name, set())
    prefix = b'\xef\xbb\xbf' if before.startswith(b'\xef\xbb\xbf') else b''
    after = prefix + new_text.encode('utf-8')
    metadata_after = (json.dumps(metadata, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
    write_existing_updates([(sym_file, before, after), (METADATA_PATH, metadata_before, metadata_after)])


def plan_schematic_footprint(project, path, symbol_reference, footprint_reference):
    project = project.resolve()
    if path.is_symlink() or getattr(path, 'is_junction', lambda: False)():
        raise ValueError('Select a schematic file, not a link.')
    path = path.resolve()
    if not path.is_relative_to(project) or path.suffix.lower() != '.kicad_sch' or not path.is_file():
        raise ValueError('Select a .kicad_sch file inside the selected project folder.')
    check_kicad_locks(project, path)
    before = path.read_bytes()
    text = before.decode('utf-8-sig')
    if root_keyword(text) != 'kicad_sch':
        raise ValueError(f'Invalid KiCad schematic: {path}')
    try:
        version = int(direct_value(text, 'version'))
    except (TypeError, ValueError) as exc:
        raise ValueError(f'Invalid schematic version: {path}') from exc
    spans, _ = sexpr_children(text, 'symbol')
    changes = []
    for start, end in reversed(spans):
        block = text[start:end]
        if direct_value(block, 'lib_id') != symbol_reference:
            continue
        old = footprint_property(block)
        if old is not None and old[0] == footprint_reference:
            continue
        properties, _ = sexpr_children(block, 'property')
        reference = '(unknown reference)'
        for a, b in properties:
            atoms = head_atoms(block[a:b], 'property', 2)
            if atoms[0][0] == 'Reference':
                reference = atoms[1][0]
                break
        if old is not None:
            replacement = block[:old[1]] + quoted(footprint_reference) + block[old[2]:]
        else:
            if not properties:
                raise ValueError(f'Symbol {reference} has no properties; cannot add a footprint field safely.')
            at = sexpr_children(block, 'at')[0]
            if len(at) != 1:
                raise ValueError(f'Symbol {reference} has no unique position.')
            coords = head_atoms(block[at[0][0]:at[0][1]], 'at', 2)
            x, y = coords[0][0], coords[1][0]
            try:
                float(x)
                float(y)
            except ValueError as exc:
                raise ValueError(f'Invalid symbol position for {reference}') from exc
            style = ('(hide yes) (effects (font (size 1.27 1.27)))' if version >= 20260306
                     else '(effects (font (size 1.27 1.27)) hide)')
            field = f'\n\t\t(property "Footprint" {quoted(footprint_reference)} (at {x} {y} 0) {style})'
            position = properties[-1][1]
            replacement = block[:position] + field + block[position:]
        text = text[:start] + replacement + text[end:]
        changes.append((reference, old[0] if old else '(missing)'))
    prefix = b'\xef\xbb\xbf' if before.startswith(b'\xef\xbb\xbf') else b''
    return before, prefix + text.encode('utf-8'), list(reversed(changes))


def apply_schematic_footprint(project, path, before, after):
    path = path.resolve()
    check_kicad_locks(project.resolve(), path)
    if read_snapshot(path) != before:
        raise ValueError('The schematic changed since the preview. Reload and retry.')
    index = 1
    while True:
        suffix = '' if index == 1 else f'.{index}'
        backup = path.with_name(path.name + '.loader-backup' + suffix)
        try:
            with backup.open('xb') as stream:
                stream.write(before)
                stream.flush()
                os.fsync(stream.fileno())
            break
        except FileExistsError:
            index += 1
    try:
        if read_snapshot(path) != before:
            raise ValueError('The schematic changed while creating the backup. No changes were applied.')
        write_atomic(path, after)
    except (OSError, ValueError) as exc:
        raise RuntimeError(f'{exc}. Backup saved at {backup}') from exc
    return backup


def removal_table(path, root, entries):
    original = read_snapshot(path)
    if original is None:
        raise ValueError(f'Library table is missing: {path}')
    text = original.decode('utf-8-sig')
    if root_keyword(text) != root:
        raise ValueError(f'Invalid library table: {path}')
    spans, _ = sexpr_children(text, 'lib')
    wanted = {name.casefold(): (name, uri) for name, uri in entries}
    found = set()
    remove = []
    for start, end in spans:
        entry = text[start:end]
        name, uri = direct_value(entry, 'name'), direct_value(entry, 'uri')
        if not name or uri is None:
            raise ValueError(f'Invalid library entry in {path}')
        key = name.casefold()
        if key in wanted:
            if key in found or (name, uri) != wanted[key] or direct_value(entry, 'type') != 'KiCad':
                raise ValueError(f'Library entry {name} has changed in {path}')
            found.add(key)
            remove.append((start, end))
        elif any(uri == expected_uri for _, expected_uri in entries):
            raise ValueError(f'Library {name} also references a file being removed in {path}')
    if found != set(wanted):
        raise ValueError(f'Expected library entry is missing from {path}')
    for start, end in reversed(remove):
        text = text[:start] + text[end:]
    return original, text.encode('utf-8')


def remove_component(project, component_name, displayed_component=None):
    project = project.resolve()
    metadata, metadata_before = load_metadata()
    saved = metadata['projects'].get(project_key(project))
    if saved is None:
        raise ValueError('This project has no saved imports. Reload the selected project.')
    matches = [item for item in saved['components'] if item['name'] == component_name]
    if len(matches) != 1 or (displayed_component is not None and matches[0] != displayed_component):
        raise ValueError('The selected component has changed. Reload the project and try again.')
    component = matches[0]
    if safe_name(component_name) != component_name:
        raise ValueError('Invalid component name in metadata')

    def reference_parts(reference):
        nickname, separator, item = reference.partition(':')
        if not separator or not item or safe_name(nickname) != nickname:
            raise ValueError(f'Invalid library reference in metadata: {reference}')
        return nickname, item

    symbols = {}
    for item in component['symbols']:
        nickname, symbol = reference_parts(item['reference'])
        if nickname != component_name and not nickname.startswith(component_name + '__'):
            raise ValueError(f'Unexpected symbol library in metadata: {nickname}')
        symbols.setdefault(nickname, set()).add(symbol)
    footprints = set()
    for item in component['footprints']:
        nickname, footprint = reference_parts(item['reference'])
        if nickname != component_name or safe_name(footprint) != footprint:
            raise ValueError(f'Unexpected footprint in metadata: {item["reference"]}')
        footprints.add(footprint)
    models = component.get('models', [])
    model_names = [model['name'] for model in models]
    if (any(safe_name(name) != name or Path(name).suffix.lower() not in ('.step', '.stp', '.wrl')
            for name in model_names)
            or len({name.casefold() for name in model_names}) != len(model_names)):
        raise ValueError('Invalid 3D model names in metadata')
    if not symbols and not footprints:
        raise ValueError('The component has no recorded symbol or footprint files')
    symbol_keys = {name.casefold() for name in symbols}
    for other in saved['components']:
        if other is component:
            continue
        if any(reference_parts(item['reference'])[0].casefold() in symbol_keys for item in other['symbols']):
            raise ValueError('A symbol library is shared with another component; removal cancelled')
        if footprints and any(reference_parts(item['reference'])[0].casefold() == component_name.casefold()
                              for item in other['footprints']):
            raise ValueError('A footprint library is shared with another component; removal cancelled')
        if models and other['name'].casefold() == component_name.casefold():
            raise ValueError('A 3D model directory is shared with another component; removal cancelled')

    def is_link(path):
        return path.is_symlink() or getattr(path, 'is_junction', lambda: False)()

    target = project / 'ImportedComponents'
    if not target.is_dir() or target.resolve().parent != project or is_link(target):
        raise ValueError('ImportedComponents is missing or points outside the selected project')
    files = []
    for nickname, expected in symbols.items():
        path = target / f'{nickname}.kicad_sym'
        if is_link(path) or not path.is_file() or path.resolve().parent != target.resolve():
            raise ValueError(f'Symbol library is missing or is a link: {path}')
        content = path.read_bytes()
        text = content.decode('utf-8-sig')
        if root_keyword(text) != 'kicad_symbol_lib':
            raise ValueError(f'Invalid symbol library: {path}')
        spans, _ = sexpr_children(text, 'symbol')
        actual = [head_atoms(text[start:end], 'symbol', 1)[0][0] for start, end in spans]
        if len(actual) != len(expected) or set(actual) != expected:
            raise ValueError(f'Symbol library contains unexpected symbols: {path}')
        files.append((path, content))
    fp_dir = target / f'{component_name}.pretty' if footprints else None
    if fp_dir is not None:
        if (is_link(fp_dir) or not fp_dir.is_dir()
                or fp_dir.resolve().parent != target.resolve()):
            raise ValueError(f'Footprint library is missing or is a link: {fp_dir}')
        expected = {fp_dir / f'{name}.kicad_mod' for name in footprints}
        if set(fp_dir.iterdir()) != expected:
            raise ValueError(f'Footprint library contains missing or unexpected files: {fp_dir}')
        for path in sorted(expected):
            if is_link(path) or not path.is_file() or path.resolve().parent != fp_dir.resolve():
                raise ValueError(f'Footprint is missing or is a link: {path}')
            files.append((path, path.read_bytes()))
    model_dir = target / f'{component_name}.3dshapes' if models else None
    if model_dir is not None:
        if (is_link(model_dir) or not model_dir.is_dir()
                or model_dir.resolve().parent != target.resolve()):
            raise ValueError(f'3D model directory is missing or is a link: {model_dir}')
        expected = {model_dir / name for name in model_names}
        if set(model_dir.iterdir()) != expected:
            raise ValueError(f'3D model directory contains missing or unexpected files: {model_dir}')
        for path in sorted(expected):
            if is_link(path) or not path.is_file() or path.resolve().parent != model_dir.resolve():
                raise ValueError(f'3D model is missing or is a link: {path}')
            files.append((path, path.read_bytes()))

    updates = []
    if symbols:
        table = project / 'sym-lib-table'
        entries = [(name, f'${{KIPRJMOD}}/ImportedComponents/{name}.kicad_sym') for name in symbols]
        before, after = removal_table(table, 'sym_lib_table', entries)
        updates.append((table, before, after))
    if footprints:
        table = project / 'fp-lib-table'
        entries = [(component_name, f'${{KIPRJMOD}}/ImportedComponents/{component_name}.pretty')]
        before, after = removal_table(table, 'fp_lib_table', entries)
        updates.append((table, before, after))
    saved['components'].remove(component)
    metadata_after = (json.dumps(metadata, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
    updates.append((METADATA_PATH, metadata_before, metadata_after))

    staging = Path(tempfile.mkdtemp(prefix='.removing-', dir=target))
    moved = []
    changed = []
    try:
        for index, (path, before) in enumerate(files):
            if read_snapshot(path) != before:
                raise ValueError(f'File changed during removal; retry: {path}')
            backup = staging / str(index)
            os.replace(path, backup)
            moved.append((path, backup))
        for path, before, after in updates:
            if read_snapshot(path) != before:
                raise ValueError(f'File changed during removal; retry: {path}')
            if before != after:
                write_atomic(path, after)
                changed.append((path, before, after))
    except Exception as exc:
        errors = []
        for path, before, after in reversed(changed):
            try:
                if read_snapshot(path) != after:
                    raise OSError('file changed after it was written')
                write_atomic(path, before)
            except OSError as rollback_error:
                errors.append(f'{path}: {rollback_error}')
        for path, backup in reversed(moved):
            try:
                if path.exists():
                    raise OSError('original path is occupied')
                os.replace(backup, path)
            except OSError as rollback_error:
                errors.append(f'{path}: {rollback_error}')
        if not errors:
            try:
                staging.rmdir()
            except OSError as rollback_error:
                errors.append(f'{staging}: {rollback_error}')
        if errors:
            raise RuntimeError(f'{exc}; rollback incomplete: {"; ".join(errors)}') from exc
        raise

    warnings = []
    for _, backup in moved:
        try:
            backup.unlink()
        except OSError as exc:
            warnings.append(f'Could not remove temporary file {backup}: {exc}')
    for directory in (fp_dir, model_dir, staging):
        if directory is not None:
            try:
                directory.rmdir()
            except OSError as exc:
                warnings.append(f'Could not remove empty directory {directory}: {exc}')
    return warnings


def enable_primary_display_dpi():
    if sys.platform != 'win32':
        return None
    import ctypes

    try:
        user32 = ctypes.WinDLL('user32', use_last_error=True)
        if user32.SetProcessDPIAware() or user32.IsProcessDPIAware():
            return None
        error = ctypes.get_last_error()
        return f'Windows did not enable DPI awareness (error {error}).'
    except (OSError, AttributeError) as exc:
        return f'Windows DPI awareness could not be configured: {exc}'


def main():
    dpi_warning = enable_primary_display_dpi()
    root = tk.Tk()
    if dpi_warning:
        messagebox.showwarning('Display scaling', dpi_warning, parent=root)
    root.title('KiCad 10 batch component importer')
    root.geometry('1050x720')
    root.minsize(760, 560)
    source = tk.StringVar()
    destination = tk.StringVar()
    search = tk.StringVar()
    status = tk.StringVar(value='Select a KiCad project to browse its saved imports.')
    detail = tk.StringVar(value='Select a symbol to see footprint candidates from its component folder.')
    frame = ttk.Frame(root, padding=12)
    frame.pack(fill='both', expand=True)

    ttk.Label(frame, text='Source folder (Library/Component/KiCADv6, searched recursively):').pack(anchor='w')
    source_row = ttk.Frame(frame)
    source_row.pack(fill='x', pady=(0, 8))
    source_entry = ttk.Entry(source_row, textvariable=source)
    source_entry.pack(side='left', fill='x', expand=True)

    ttk.Label(frame, text='KiCad project folder (browse for a .kicad_pro file):').pack(anchor='w')
    project_row = ttk.Frame(frame)
    project_row.pack(fill='x', pady=(0, 8))
    project_entry = ttk.Entry(project_row, textvariable=destination)
    project_entry.pack(side='left', fill='x', expand=True)

    notebook = ttk.Notebook(frame)
    notebook.pack(fill='both', expand=True)
    browser = ttk.Frame(notebook, padding=8)
    log_frame = ttk.Frame(notebook, padding=8)
    notebook.add(browser, text='Symbols and footprints')
    notebook.add(log_frame, text='Import log')
    output = scrolledtext.ScrolledText(log_frame, state='disabled', wrap='word')
    output.pack(fill='both', expand=True)

    def log(message):
        output.configure(state='normal')
        output.insert('end', message + '\n')
        output.see('end')
        output.configure(state='disabled')
        root.update_idletasks()

    ttk.Label(
        browser,
        text=('Footprints are grouped by source folder and are not automatically verified. '
              'New imports with three candidates default to the second.'),
        wraplength=950,
    ).pack(anchor='w')
    search_row = ttk.Frame(browser)
    search_row.pack(fill='x', pady=(8, 4))
    ttk.Label(search_row, text='Filter symbols:').pack(side='left')
    ttk.Entry(search_row, textvariable=search).pack(side='left', fill='x', expand=True, padx=6)

    columns = ttk.Panedwindow(browser, orient='horizontal')
    columns.pack(fill='both', expand=True)
    symbol_column = ttk.Frame(columns)
    footprint_column = ttk.Frame(columns)
    columns.add(symbol_column, weight=1)
    columns.add(footprint_column, weight=1)

    def scrolled_list(parent, label, padding=0):
        ttk.Label(parent, text=label).pack(anchor='w')
        container = ttk.Frame(parent)
        container.pack(fill='both', expand=True, padx=(0, padding))
        widget = tk.Listbox(container, exportselection=False)
        vertical = ttk.Scrollbar(container, orient='vertical', command=widget.yview)
        horizontal = ttk.Scrollbar(container, orient='horizontal', command=widget.xview)
        widget.configure(yscrollcommand=vertical.set, xscrollcommand=horizontal.set)
        widget.grid(row=0, column=0, sticky='nsew')
        vertical.grid(row=0, column=1, sticky='ns')
        horizontal.grid(row=1, column=0, sticky='ew')
        container.rowconfigure(0, weight=1)
        container.columnconfigure(0, weight=1)
        return widget

    symbol_list = scrolled_list(symbol_column, 'Symbols (library:name)', 6)
    footprint_list = scrolled_list(footprint_column, 'Footprint candidates (library:name)')

    ttk.Label(browser, textvariable=detail, wraplength=950).pack(anchor='w', pady=(6, 2))
    buttons = ttk.Frame(browser)
    buttons.pack(fill='x')
    primary_buttons = ttk.Frame(browser)
    primary_buttons.pack(fill='x', pady=(6, 0))
    visible_symbols = []
    visible_footprints = []
    components = []
    loaded_project = None

    def show_footprints(_event=None):
        visible_footprints.clear()
        footprint_list.delete(0, 'end')
        selected = symbol_list.curselection()
        if not selected:
            detail.set('Select a symbol to see footprint candidates from its component folder.')
            return
        component, symbol = visible_symbols[selected[0]]
        if symbol is None:
            references = [item['reference'] for item in component['footprints']]
            default = ''
            detail.set('This folder contained footprints but no symbol. Copy a footprint name for KiCad.')
        else:
            references = symbol['footprints']
            default = symbol['default_footprint']
            if default and default not in references:
                detail.set(f'Symbol default: {default} (not among the imported candidates).')
            elif default:
                detail.set(f'Symbol default: {default}. Check each candidate before use.')
            else:
                detail.set('No imported default is set. Choose and assign a compatible footprint in KiCad.')
        for reference in references:
            visible_footprints.append(reference)
            item = next((fp for fp in component['footprints'] if fp['reference'] == reference), None)
            source_file = item.get('source_file') if item else None
            source_label = f'  [source: {Path(source_file).name}]' if source_file else ''
            label = reference + source_label + ('  [symbol default]' if reference == default else '')
            footprint_list.insert('end', label)

    def filter_symbols(*_args):
        visible_symbols.clear()
        symbol_list.delete(0, 'end')
        query = search.get().strip().casefold()
        for component in components:
            if component['symbols']:
                entries = [(component, symbol, symbol['reference']) for symbol in component['symbols']]
            else:
                entries = [(component, None, f'[footprints only] {component["name"]}')]
            for part, symbol, label in entries:
                if query in label.casefold() or query in part['name'].casefold():
                    visible_symbols.append((part, symbol))
                    symbol_list.insert('end', label)
        show_footprints()

    def reload_saved(show_errors=True):
        nonlocal loaded_project
        loaded_project = None
        components.clear()
        value = destination.get().strip()
        if not value or not Path(value).is_dir():
            filter_symbols()
            status.set('Select an existing KiCad project folder.')
            return
        try:
            metadata, _ = load_metadata()
            project = metadata['projects'].get(project_key(Path(value)))
            if project:
                components.extend(sorted(project['components'], key=lambda item: item['name'].casefold()))
            loaded_project = project_key(Path(value))
            filter_symbols()
            count = sum(len(item['symbols']) for item in components)
            status.set(f'{len(components)} saved component folder(s), {count} symbol(s).')
        except (OSError, ValueError) as exc:
            filter_symbols()
            status.set(f'Could not load metadata: {exc}')
            if show_errors:
                messagebox.showerror('Cannot load metadata', str(exc))

    def remember_folders(_event=None):
        try:
            invalid = save_recent_folders(source.get(), destination.get())
        except (OSError, ValueError) as exc:
            status.set(f'Could not remember folders: {exc}')
            messagebox.showerror('Cannot remember folders', str(exc))
            return
        if invalid:
            status.set(f'Folder not remembered because it does not exist: {", ".join(invalid)}')

    def browse_source():
        options = {}
        current = source.get().strip()
        if current and Path(current).is_dir():
            options['initialdir'] = current
        selected = filedialog.askdirectory(**options)
        if selected:
            source.set(selected)
            remember_folders()

    def browse_project():
        options = {
            'title': 'Select a KiCad project',
            'filetypes': (('KiCad project files', '*.kicad_pro'),),
        }
        current = destination.get().strip()
        if current and Path(current).is_dir():
            options['initialdir'] = current
        selected = filedialog.askopenfilename(**options)
        if selected:
            destination.set(str(Path(selected).parent))
            reload_saved()
            remember_folders()

    def copy_symbol(_event=None):
        selected = symbol_list.curselection()
        if not selected or visible_symbols[selected[0]][1] is None:
            messagebox.showinfo('Copy symbol', 'Select a symbol first.')
            return
        reference = visible_symbols[selected[0]][1]['reference']
        root.clipboard_clear()
        root.clipboard_append(reference)
        status.set(f'Copied symbol: {reference}')

    def copy_footprint(_event=None):
        selected = footprint_list.curselection()
        if not selected:
            messagebox.showinfo('Copy footprint', 'Select a footprint first.')
            return
        reference = visible_footprints[selected[0]]
        root.clipboard_clear()
        root.clipboard_append(reference)
        status.set(f'Copied footprint: {reference}')

    def selected_pair():
        symbol_selection, footprint_selection = symbol_list.curselection(), footprint_list.curselection()
        if not symbol_selection or not footprint_selection:
            raise ValueError('Select both a symbol and a footprint candidate.')
        component, symbol = visible_symbols[symbol_selection[0]]
        if symbol is None:
            raise ValueError('The selected component has no symbol.')
        value = destination.get().strip()
        if not value or not Path(value).is_dir() or project_key(Path(value)) != loaded_project:
            raise ValueError('Reload the selected project before changing footprints.')
        return Path(value), component, symbol, visible_footprints[footprint_selection[0]]

    def set_primary():
        try:
            project, component, symbol, footprint = selected_pair()
        except ValueError as exc:
            messagebox.showerror('Cannot set primary footprint', str(exc))
            return
        if not messagebox.askyesno(
                'Set primary footprint',
                f'Set {footprint} as the default for {symbol["reference"]}?\n\n'
                'Close the KiCad project and Symbol Editor first. Already placed symbols '
                'are not changed; use "Apply to schematic..." separately if needed.',
                default='no'):
            return
        try:
            set_primary_footprint(project, component['name'], symbol['reference'], footprint, component)
        except (OSError, ValueError, RuntimeError) as exc:
            messagebox.showerror('Cannot set primary footprint', str(exc))
            return
        symbol_reference = symbol['reference']
        reload_saved()
        for index, (_, item) in enumerate(visible_symbols):
            if item is not None and item['reference'] == symbol_reference:
                symbol_list.selection_set(index)
                symbol_list.see(index)
                show_footprints()
                if footprint in visible_footprints:
                    footprint_list.selection_set(visible_footprints.index(footprint))
                break
        status.set(f'Primary footprint for {symbol_reference}: {footprint}')
        log(f'Set primary footprint for {symbol_reference}: {footprint}')

    def apply_to_schematic():
        try:
            project, component, symbol, footprint = selected_pair()
        except ValueError as exc:
            messagebox.showerror('Cannot update schematic', str(exc))
            return
        filename = filedialog.askopenfilename(
            title='Select one project schematic sheet',
            initialdir=str(project),
            filetypes=(('KiCad schematics', '*.kicad_sch'),),
        )
        if not filename:
            return
        path = Path(filename)
        try:
            selected_import(project, component['name'], symbol['reference'], footprint, component)
            before, after, changes = plan_schematic_footprint(project, path, symbol['reference'], footprint)
        except (OSError, ValueError, RuntimeError) as exc:
            messagebox.showerror('Cannot update schematic', str(exc))
            return
        if not changes:
            messagebox.showinfo('No schematic changes',
                                'No matching placed symbols need updating in this sheet.')
            return
        preview = '\n'.join(f'{reference}: {old}' for reference, old in changes[:12])
        if len(changes) > 12:
            preview += f'\n... and {len(changes) - 12} more'
        if not messagebox.askyesno(
                'Update placed symbols',
                f'Update {len(changes)} matching symbol(s) in {path.name} to {footprint}?\n\n'
                f'Current values:\n{preview}\n\n'
                'Existing assignments will be replaced. A backup will be created. '
                'Close KiCad first; afterwards, update the PCB from the schematic.',
                icon='warning', default='no'):
            return
        try:
            selected_import(project, component['name'], symbol['reference'], footprint, component)
            current, planned, current_changes = plan_schematic_footprint(
                project, path, symbol['reference'], footprint
            )
            if (current, planned, current_changes) != (before, after, changes):
                raise ValueError('The schematic changed since the preview. Retry the operation.')
            backup = apply_schematic_footprint(project, path, before, after)
        except (OSError, ValueError, RuntimeError) as exc:
            messagebox.showerror('Cannot update schematic', str(exc))
            return
        log(f'Updated {len(changes)} placed symbol(s) in {path}. Backup: {backup}')
        status.set(f'Updated {len(changes)} placed symbol(s); backup: {backup.name}')
        messagebox.showinfo('Schematic updated',
                            f'Updated {len(changes)} placed symbol(s).\nBackup: {backup}\n\n'
                            'Reopen KiCad and update the PCB from the schematic.')

    def delete_selected():
        selected = symbol_list.curselection()
        if not selected:
            messagebox.showinfo('Delete component', 'Select a symbol or footprints-only component first.')
            return
        value = destination.get().strip()
        if not value or not Path(value).is_dir() or project_key(Path(value)) != loaded_project:
            messagebox.showerror('Project changed', 'Reload the selected project before deleting a component.')
            return
        component, _ = visible_symbols[selected[0]]
        name = component['name']
        if not messagebox.askyesno(
                'Delete imported component',
                f'Delete the entire imported component "{name}" from this project?\n\n'
                f'This deletes its project library files ({len(component["symbols"])} symbols, '
                f'{len(component["footprints"])} footprints), including any edits to them. '
                'Its library entries and metadata will also be removed.\n\n'
                'Original downloaded files and placed schematic/board items are not deleted. '
                'Existing designs may need their library links repaired. This cannot be undone.',
                icon='warning', default='no'):
            return
        try:
            warnings = remove_component(Path(value), name, component)
        except (OSError, ValueError, RuntimeError) as exc:
            messagebox.showerror('Component not deleted', str(exc))
            return
        log(f'Deleted imported component {name} from project {value}.')
        reload_saved()
        status.set(f'Deleted imported component: {name}')
        if warnings:
            messagebox.showwarning('Component deleted with cleanup warning', '\n'.join(warnings))

    def open_metadata():
        if not METADATA_PATH.is_file():
            messagebox.showinfo('Metadata', f'The metadata file will be created after an import:\n{METADATA_PATH}')
            return
        try:
            if sys.platform == 'win32':
                os.startfile(str(METADATA_PATH))
            elif sys.platform == 'darwin':
                subprocess.Popen(['open', str(METADATA_PATH)])
            else:
                subprocess.Popen(['xdg-open', str(METADATA_PATH)])
        except OSError as exc:
            messagebox.showerror('Cannot open metadata', str(exc))

    def run():
        source_value, project_value = source.get().strip(), destination.get().strip()
        if not source_value or not project_value:
            messagebox.showerror('Missing folder', 'Select both the source and KiCad project folders.')
            return
        sp, dp = Path(source_value), Path(project_value)
        if not sp.is_dir() or not dp.is_dir():
            messagebox.showerror('Missing folder', 'Select existing source and KiCad project folders.')
            return
        remember_folders()
        notebook.select(log_frame)
        import_button.configure(state='disabled')
        try:
            process_all(sp.resolve(), dp.resolve(), log)
        except Exception as exc:
            messagebox.showerror('Import could not start', str(exc))
        finally:
            import_button.configure(state='normal')
            reload_saved()

    def project_entry_changed(_event):
        value = destination.get().strip()
        if not value or not Path(value).is_dir() or project_key(Path(value)) != loaded_project:
            reload_saved(show_errors=False)
        remember_folders()

    def close():
        remember_folders()
        root.destroy()

    ttk.Button(source_row, text='Browse...', command=browse_source).pack(side='left', padx=(6, 0))
    ttk.Button(project_row, text='Browse...', command=browse_project).pack(side='left', padx=(6, 0))
    ttk.Button(project_row, text='Reload saved', command=reload_saved).pack(side='left', padx=(6, 0))
    ttk.Button(buttons, text='Copy selected symbol', command=copy_symbol).pack(side='left')
    ttk.Button(buttons, text='Copy selected footprint', command=copy_footprint).pack(side='left', padx=6)
    ttk.Button(buttons, text='Delete component...', command=delete_selected).pack(side='left', padx=6)
    ttk.Button(buttons, text='Open metadata file', command=open_metadata).pack(side='right')
    ttk.Button(primary_buttons, text='Set selected as primary...', command=set_primary).pack(side='left')
    ttk.Button(primary_buttons, text='Apply to schematic...', command=apply_to_schematic).pack(side='left', padx=6)
    symbol_list.bind('<<ListboxSelect>>', show_footprints)
    symbol_list.bind('<Double-Button-1>', copy_symbol)
    footprint_list.bind('<Double-Button-1>', copy_footprint)
    source_entry.bind('<FocusOut>', remember_folders)
    project_entry.bind('<FocusOut>', project_entry_changed)
    search.trace_add('write', filter_symbols)
    root.protocol('WM_DELETE_WINDOW', close)

    ttk.Label(frame, text=f'Metadata beside program: {METADATA_PATH}', wraplength=1000).pack(anchor='w', pady=(7, 0))
    ttk.Label(frame, textvariable=status, wraplength=1000).pack(anchor='w', pady=(3, 0))
    footer = ttk.Frame(frame)
    footer.pack(fill='x', pady=(5, 0))
    ttk.Label(footer, text='Double-click a name to copy it. 3D models are imported if available.').pack(side='left')
    import_button = ttk.Button(footer, text='Import all component folders', command=run)
    import_button.pack(side='right')
    try:
        metadata, _ = load_metadata()
        recent = metadata.get('recent_folders', {})
        source.set(recent.get('source', ''))
        destination.set(recent.get('project', ''))
        if destination.get():
            reload_saved()
    except (OSError, ValueError) as exc:
        status.set(f'Could not restore folders: {exc}')
        messagebox.showerror('Cannot restore folders', str(exc))
    root.mainloop()


if __name__ == '__main__':
    main()
