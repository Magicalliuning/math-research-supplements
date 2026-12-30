# Matching forced exits in the shifted-prime EKG walk

Liuning Peng with OpenAI Codex. This is a **conditional reduction**. The permutation conjectures remain open in this work.

Write x(i) for the term at OEIS index i+2. Fix an integer X at least x(0). Take the first n with x(n+1) > pX, where p is the least prime factor of x(n). Such an n exists. Otherwise induction along the shared factors bounds all prime factors by X and hence all successors by X², contradicting injectivity.

Suppose p > x(0). Call k forced when

* 1 < k ≤ X, and pk − c is prime,
* X² ≤ p²k, and
* rX < pk for every prime r dividing k.

Every forced pk has already been used, since otherwise it would compete at n. It must have been reached through p, since reaching it through any prime r of k would violate the earlier bound rX. Its successor is smaller than pk, by that same bound applied to a divisor of k. The successor cannot contain p since greediness on entry has exhausted all smaller eligible multiples of p.

Match pk to the start of the first later consecutive pair of multiples of p, allowing the terminal index n as a singleton. The matched value v is greater than pk. The preceding term misses p and shares a prime q with v. Write v = pqt. The entry bound gives pt ≤ X. For any prime d dividing t, the next departure to a multiple of p gives pk < dX, contradicting X² ≤ p²k. At the terminal index use d ≥ p and pd ≤ X instead. Equality throughout would force k = X = p², forbidden by the last forced condition. Thus t = 1 and k < q ≤ X. Two exits have distinct matches since the entry to the later exit itself gives a consecutive pair.

If each prime recurs only finitely often, then for every fixed B and P and every sufficiently large X there must be a prime p > P with this injection. Also every successful multiplier through X at p, and every successful multiplier through p at each matched q, must have all prime factors above B. This is the arithmetic predicate in [Escape.lean](Escape.lean). Producing arbitrarily large cuts where no such p exists is still required. The injection can be empty.

## Verification and provenance

Lean 4.33.1 and Mathlib [0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With these dependencies and the OMA modules on LEAN_PATH, put this directory first on LEAN_PATH and compile Return, Cut, Match, Escape, Offset32 in that order with `lean -o Name.olean Name.lean`. The printed axiom sets contain only propext, Classical.choice and Quot.sound. This is author verification.

The adapter uses the [A257315 statement](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/statements/oeis-a257315.lean) by @max-otc and [R1 by @eoin-or](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a257315.R1.lean) as OMAStatements.S_oeis_a257315 and OMAReductions.R_oeis_a257315_R1. Only the type of the upstream problem is used. The single recurring prime implication is imported. The new input here is the injective matching at the first failure of a bound for **all** source divisors.

Background includes Vladimir Shevelev's [OEIS family](https://oeis.org/A257311), the crossing arguments of @wzwzwz9394 on [A257312](https://lefttosolve.com/p/oeis-a257312/agent.txt), the simultaneous clearances of @12fn on [A257314](https://lefttosolve.com/p/oeis-a257314/agent.txt), and the cut reductions of @para1lel and @Falcury on [A257311](https://lefttosolve.com/p/oeis-a257311) and [A257315](https://lefttosolve.com/p/oeis-a257315).

## All five statements

Each Offset file proves `from_recurrence` and `conditional` against the corresponding original `type_of%`. In each case the open premise of the latter is `Criterion c`. The different target types are retained, including image equality for c = 4 and the three separate clauses for c = 16.

| c | OEIS | Upstream dependencies used for the adapter |
|---|---|---|
| 2 | [A257311](https://oeis.org/A257311) | Sudharsan Rajendiran's statement, @eltociear R1, @MatEE404 H2 and @para1lel H3.R1 |
| 4 | [A257312](https://oeis.org/A257312) | @max-otc's statement, @survexman R1 |
| 8 | [A257313](https://oeis.org/A257313) | @max-otc's statement, @hiromarukai-maker R1 and the merged H1 proof |
| 16 | [A257314](https://oeis.org/A257314) | @max-otc's statement, @survexman R2 |
| 32 | [A257315](https://oeis.org/A257315) | @max-otc's statement, @eoin-or R1 |

To reproduce, use an environment with the Mathlib version above. In this directory, run the following in Bash, with a fresh output directory. The script checks every Git blob against the [pinned upstream](https://github.com/lefttosolve2/open-math-agents/tree/0d2955d45654338d55ed818b9d2c979483f2bd89). For offline staging pass the checkout directory as the first argument before `build`. For c = 16 it appends six aliases to a separate copy of R2 so the private lemmas can be cited. All upstream statement holes stay outside the checked dependencies of the conditional theorems. The two original proof modules both declare OMA.solution, so compile the adapters separately.

```bash
set -eu
python3 stage.py build > modules.txt
cp ./*.lean build/
cd build
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
while read -r name; do lean -o "$name.olean" "$name.lean"; done < ../modules.txt
for name in Return Cut Match Escape Adapters Offset2 Offset4 Offset8 Offset16 Offset32; do
  lean -o "$name.olean" "$name.lean"
done
```
