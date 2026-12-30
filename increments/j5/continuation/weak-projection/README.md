# From a weak conditional test to a strict witness price

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proofs and verification. This is a supporting result for [the two-qutrit question](https://lefttosolve.com/p/two-qutrit-absolutely-ppt-absolutely-separable). The setting is the projection argument in [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim is made.

## Statement

[WeakProjection.lean](WeakProjection.lean) works in any finite complex dimension with an arbitrary set S of test vectors. Write ⟨X,Y⟩ for the real part of the trace of XY. A test matrix is Hermitian and nonnegative on S. A form C conditional at a unit vector z is Hermitian, kills z and is nonnegative on those vectors of S perpendicular to z. Write P = zz†.

Let X be positive semidefinite and suppose some test matrix Z has ⟨X,Z⟩ < 0. Let W be a test matrix with real trace one, Wz = μz and μ < 1. If ⟨X,W⟩ ≤ 0, then **one** trace-one conditional C satisfies

    ⟨X,P⟩ + r⟨X,C⟩ < 0

for every r > 0 with (1+r)μ > 1. If ⟨X,P⟩ = 0, this same C works for every positive r. This is `Qutrit.WeakProjection.simultaneous_obstruction`.

Consequently, at a fixed r > 0 with (1+r)μ > 1, a **weak** lower bound of zero on that expression for **all** normalized conditional C implies ⟨X,W⟩ > 0. This is `strict_of_weak`.

## Why the zero case matters

When ⟨X,P⟩ is positive, normalize W−μP. When it vanishes, positivity gives Xz = 0, so compressing Z by I−P preserves the negative price. The compression is conditional. If the weak test held, W−μP would have zero price and positive trace. Adding a suitable positive multiple of it to the compression would give positive trace with the same negative price, contradicting the weak test after normalization.

For the application X is the partial transpose of the state, S consists of product vectors, and W is a transposed contact witness. This file proves the abstract implication. The uniform conditional inequality and the remaining spectra are open obligations here. The argument does not assert strictness at (1+r)μ = 1 or for tables restricted by additional positivity constraints.

## Replay

Use Lean 4.33.1 and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. Run `bash replay.sh` in this directory. Only Mathlib and the Lean toolchain are needed. The script checks the source hashes and rebuilds in an empty directory, then invokes leanchecker on the module. [Verification output](verification.txt) records the author checks. No independent platform acceptance is implied.
