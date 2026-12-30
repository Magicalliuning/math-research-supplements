"""Prepare the dependencies of Monic from a pinned, licensed source checkout.
External code Copyright 2026 Frankie Wang, Apache-2.0.
The output is a separate directory, using the 4.36.0 compatibility patches.
"""
from pathlib import Path
import hashlib, subprocess, sys
source = Path(sys.argv[1]).resolve()
dest = Path(sys.argv[2]).resolve()
recipes = Path(__file__).resolve().parent
subprocess.run([sys.executable, str(recipes/'prepare-numerator.py'), str(source), str(dest)],check=True)
manifest = recipes/'monic-files.sha256'
for entry in manifest.read_text().splitlines():
    digest, name = entry.split('  ')
    f = dest/name
    if not f.exists():
        text = subprocess.check_output(['git','-C',str(source),'show','HEAD:'+name]).decode()
        if name.endswith('/ModularPolynomial/CoefficientQExpansion.lean'):
            pos = text.index('theorem isIntegral_powerSeries_polynomial_prod_coeff')
            start = text.index('      simp only [Finset.prod_empty, Polynomial.coeff_one, apply_ite', pos)
            end = text.index('  | @insert i s hi ih', start)
            text = text[:start] + """      -- Compatibility with 4.36. Avoid trying to unify the integrality
      -- proofs for zero and one across unresolved coefficient indices.
      rw [Finset.prod_empty, Polynomial.coeff_one]
      split
      · rw [PowerSeries.coeff_one]
        split
        · exact isIntegral_one
        · exact isIntegral_zero
      · rw [map_zero]
        exact isIntegral_zero
""" + text[end:]
            text = text.replace('    split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero',
                                '    split\n    · exact isIntegral_one\n    · exact isIntegral_zero')
        if name.endswith(('/QExpansion/Polynomial.lean','/QExpansion/Identity.lean')):
            text = text.replace('using Nat.strong_induction_on with\n    | h ',
                                'using Nat.strong_induction_on with\n    | ind ')
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_text(text)
    if hashlib.sha256(f.read_bytes()).hexdigest()!=digest:
        raise RuntimeError('Unmatched source '+name)
print('Prepared and verified',len(manifest.read_text().splitlines()),'modules')
