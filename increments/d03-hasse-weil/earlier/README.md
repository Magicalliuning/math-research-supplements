# Earlier D03 lemmas

These are the previously Lean-checked parts of the D03 project of Magicalliuning, developed with Gemini and recovered from the archived work. Their historical author checks used Lean 4.34.1 and the Mathlib pin in the parent directory. They are separate from the later two-prime argument. No third-party gln source is included.

* [AnalyticHelper](HasseWeilElliptic/AnalyticHelper.lean) shows how a symmetric root-count identity combined with root bounds identifies an Euler factor. It recovers positive power sums from the factor and removes the gamma and conductor factors of an entire completion.
* [AuditVerified](AuditVerified.lean) gives an embedding into a number field inside an algebraic closure of the rationals, and prints the axiom reports for the three results above and the embedding.
* [FieldTransportPureCheck](FieldTransportPureCheck.lean) transports primes and valuations, compares residue cardinalities and reindexes Euler products. **Its L-function and L-series transport theorems assume equality of the matching local polynomials** (`hloc`). No unconditional transport or full continuation theorem is claimed here. See also the earlier independent [Left to Solve reduction by ostnr](https://github.com/lefttosolve2/open-math-agents/pull/111655).

The eight recorded axiom reports contain only propext, Classical.choice and Quot.sound. These are historical author checks. The source files were compared with the archived working copies. The introductory comment of the older transport draft has been narrowed to match its actual hypotheses.

Run from this directory with the parent Mathlib environment on LEAN_PATH.

```sh
out=$(mktemp -d)
mkdir -p "$out/HasseWeilElliptic"
export LEAN_PATH="$out:$LEAN_PATH"
lean -j1 -o "$out/HasseWeilElliptic/AnalyticHelper.olean" HasseWeilElliptic/AnalyticHelper.lean
lean -j1 AuditVerified.lean
lean -j1 FieldTransportPureCheck.lean
```
