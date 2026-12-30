"""One serial replay of the Lean 4.34.1 chain, in a fresh output directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
LOCAL = (
    'TwoPrime', 'TrueFactors', 'Good', 'Incomplete', 'Tate',
    'earlier/FieldTransportPureCheck', 'Product', 'Universes', 'BadPlaces', 'Audit',
)
EXPECTED = {'propext', 'Classical.choice', 'Quot.sound'}


def sources(gln):
    libraries = tomllib.loads((gln / 'lakefile.toml').read_text())['lean_lib']
    order = []
    for line in (HERE / 'gln-files.sha256').read_text().splitlines():
        checksum, rel = line.split()
        path = gln / rel
        if hashlib.sha256(path.read_bytes()).hexdigest() != checksum:
            raise ValueError(f'Wrong source file {rel}')
        mod = rel[:-5].replace('/', '.')
        entry = max(((len(r), lib) for lib in libraries for r in lib.get('roots', [])
                     if mod == r or mod.startswith(r + '.')), key=lambda x: x[0])[1]
        opts = [f"-D{opt['name']}={str(opt['value']).lower()}"
                for opt in entry.get('leanOptions', [])]
        opts += [a for a in entry.get('weakLeanArgs', []) if a.startswith('--tstack=')]
        order.append((gln, path, rel[:-5], opts))
    if len(order) != 50:
        raise ValueError('Unexpected manifest length')
    for mod in LOCAL:
        path = HERE / (mod + '.lean')
        if not path.is_file():
            raise FileNotFoundError(path)
        order.append((path.parent, path, path.stem,
                      ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false']))
    return order


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('gln', type=Path, help='Local gln checkout')
    cli.add_argument('--plan', action='store_true', help='Verify source hashes and show file order only')
    args = cli.parse_args()
    order = sources(args.gln.resolve())
    if args.plan:
        for _, _, mod, _ in order:
            print(mod)
        return
    version = subprocess.check_output(['lean', '--version'], text=True)
    if 'version 4.34.1,' not in version:
        raise RuntimeError(version)
    out = Path(tempfile.mkdtemp(prefix='two-prime-'))
    print(f'Build directory {out}', flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    env['LEAN_PATH'] = os.pathsep.join((str(out), env.get('LEAN_PATH', '')))
    for index, (root, path, mod, opts) in enumerate(order, 1):
        dest = out / (mod + '.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        print(f'{index}/{len(order)} {mod}', flush=True)
        cmd = ['lean', '-j1', '-R', str(root), *opts, '-o', str(dest), str(path)]
        result = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        log = dest.with_suffix('.log')
        log.write_text(result.stdout)
        if result.returncode or 'sorryAx' in result.stdout:
            print(result.stdout)
            raise RuntimeError(f'Check failed in {mod}')
        if mod == 'Audit':
            print(result.stdout)
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", result.stdout)
            if len(reports) != 12:
                raise RuntimeError('Missing audit output')
            for name, axioms in reports:
                if {a.strip() for a in axioms.split(',')} != EXPECTED:
                    raise RuntimeError(f'Unexpected axiom list for {name}')
    print('Conditional theorems checked. The global premise is not proved by this replay.')


if __name__ == '__main__':
    main()
