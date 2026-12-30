"""Convert explicit nested data to certLit% terms. No proof line is evaluated."""
import ast
import re
from pathlib import Path

TAGS = {
    'List S': 'r',
    'CornerEval': 'e',
    'List StageYEval': 'y',
    'List (List Nat)': 'n2',
    'List (List (List (List Nat)))': 'n4',
}


def encode(x):
    if type(x) is list:
        yield str(len(x))
    elif type(x) is int:
        yield str(x)
        return
    elif type(x) is not tuple or len(x) != 2:
        raise ValueError("unexpected certificate data")
    for item in x:
        yield from encode(item)


def compact(raw):
    lines = ['import CertificateLiterals']
    for row in raw.decode('utf-8').splitlines():
        if 'noncomputable def ' not in row or ' := [' not in row:
            lines.append(row)
            continue
        prefix, body = row.split(' := ', 1)
        tag = TAGS[prefix.split(' : ')[-1]]
        if not re.fullmatch(r'[S.pm0-9, ()\[\]]+', body):
            raise ValueError("invalid literal")
        payload = ast.literal_eval(body.replace('S.p ', '').replace('S.m ', '-'))
        words = ' '.join(encode(payload))
        lines.append(f'{prefix} := certLit% "{tag} {words}"')
    return ('\n'.join(lines) + '\n').encode('utf-8')


if __name__ == '__main__':
    import sys
    if len(sys.argv) != 3:
        raise SystemExit('usage: pack_literals.py input.lean output.lean')
    data = compact(Path(sys.argv[1]).read_bytes())
    with Path(sys.argv[2]).open('xb') as out:
        out.write(data)
