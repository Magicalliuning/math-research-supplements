"""Prepare isolated OMA dependencies from a pinned public checkout.

Usage: python3 stage.py /path/to/open-math-agents /new/output
Alternatively, omit the checkout argument to read pinned GitHub raw blobs.
No third-party code is included in this supplement.
"""
import hashlib
from pathlib import Path
import sys
from urllib.request import urlopen

rev = "0d2955d45654338d55ed818b9d2c979483f2bd89"
out = Path(sys.argv[-1])
sources = {
    "OMAStatements/S_oeis_a257311": ("statements/oeis-a257311", "7e95851d8b67190212342b1bedf153b1569a562e"),
    "OMAStatements/S_oeis_a257312": ("statements/oeis-a257312", "afc49befdc38eda60adc85250ea6c8aebdcb6cfd"),
    "OMAStatements/S_oeis_a257313": ("statements/oeis-a257313", "6924035cff1a24b6b7ac02357797fcd1d8b389cc"),
    "OMAStatements/S_oeis_a257314": ("statements/oeis-a257314", "cc7fcc7a78cc639d19bc9ed73518b3fcc1d62f38"),
    "OMAStatements/S_oeis_a257315": ("statements/oeis-a257315", "0b393d4de6f5b3596def42becd80afc4072b9a17"),
    "OMAReductions/R_oeis_a257311_R1": ("reductions/oeis-a257311.R1", "fa5f569bce0614b65cad1730209fa5a7c67d74f7"),
    "OMAReductions/R_oeis_a257311_R1_H3_R1": ("reductions/oeis-a257311.R1.H3.R1","3d7409095c3dd051e5d8bcb7ac6ae26cf72e5165"),
    "OMAReductions/R_oeis_a257312_R1": ("reductions/oeis-a257312.R1", "411ea457b251b807846e1775658ac6afd3dac33d"),
    "OMAReductions/R_oeis_a257313_R1": ("reductions/oeis-a257313.R1", "f476169af58d57be57c82f376c55993503413193"),
    "OMAReductions/R_oeis_a257315_R1": ("reductions/oeis-a257315.R1", "776683852290648ba383f69bc3e66549a12b0bb2"),
    "Upstream/A257311H2": ("proofs/oeis-a257311.R1.H2", "b7e5c9cfc7d3df4183f1e176e2b52066a39d11a4"),
    "Upstream/A257313H1": ("proofs/oeis-a257313.R1.H1", "70a8cbfc2e45af09dba8676056a6a89dcee3525e"),
    "Upstream/A257314R2": ("reductions/oeis-a257314.R2", "bb44d0e4a6b7767e50d409eae0f639ebe10c9bfd"),
}
if len(sys.argv) not in (2, 3):
    raise SystemExit(__doc__)
for name, (path, digest) in sources.items():
    path += ".lean"
    if len(sys.argv) == 3:
        b = (Path(sys.argv[1]) / path).read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{rev}/{path}"
        b = urlopen(url, timeout=35).read()
    if hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest() != digest:
        raise ValueError(path)
    if name == "Upstream/A257314R2":
        b += b"\nnamespace OMA.R_oeis_a257314_R2\n"
        for helper in ("a_two", "head_succ", "mem_f", "a_prime", "a_inj", "spread"):
            b += f"alias f02_{helper} := {helper}\n".encode()
        b += b"end OMA.R_oeis_a257314_R2\n"
    dst = out / (name + ".lean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    with dst.open("xb") as f:
        f.write(b)
    print(name)
