# One common phase for every word of a given width

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026.

For [OEIS A303462](https://oeis.org/A303462) let L(k) be the number of digits before term k+1, and let H(k) be the ceiling of L(k)/2. The phase is L(k) modulo two. Indices in the digit stream D start at zero. A word recurs with delay s in phase p if it occurs at H(k)+s for arbitrarily large k with phase p.

## Unconditional result

For each positive width r there is **one phase p** such that every decimal r-word, including words beginning in zero, recurs in phase p at some fixed delay s between 2 and 40r²+r. Both s and the sequence of witness cuts may depend on the word. The phase may depend on r.

The earlier [Near](https://github.com/Magicalliuning/math-research-supplements/blob/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303/Near.lean) theorem gave a bounded offset at arbitrarily late cuts without a prescribed phase. To prove the stronger statement, suppose each phase has an exception. Concatenate the two exceptions, starting with the one for phase zero. Near gives arbitrarily late copies of this longer word. Pass to a fixed phase and offset by finite pigeonhole. The corresponding half of the word contradicts its choice.

In fact one common positive period P ≤ 32r² works for all words. For each word there is a P-periodic sequence whose every prefix recurs at delay zero in the common phase and which contains the word at a fixed offset s ≤ 40r²+r. Hence the word recurs at every delay s+Pn. The marker construction from [Marker](https://github.com/Magicalliuning/math-research-supplements/blob/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303/Marker.lean) now uses the concatenated payload. The phase and rotation are fixed by a second finite pigeonhole argument as the matched length tends to infinity.

## What an omission would imply

For each t there would be one starting phase p and one period P ≤ 32(t+1)² working for all projected terminal words u of length t. For each u, there would be pairs of consecutive lengths in arithmetic progression with step 2P. For every pair, all free terminal assignments of the last 2t digits occur among actual terms with that starting phase.

More precisely, for every L at least two greater than the length of an omitted number there is a base b between L and 40(t+1)²+(t+1)+PL. The base can depend on u. At length 2(b+Pn+t)+p−q for n ≥ 0 and q in {0,1}, the end phase is q. Positions q, q+2, … of the final 2t digits spell u, and all other digits of that suffix are free. The two lengths need not occur at adjacent indices. The proof adds a nonzero guard after u and invokes the [phase-preserving inventory lemma](https://github.com/Magicalliuning/math-research-supplements/blob/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303/Rows.lean). This strengthens the separate arbitrary-suffix existence in [BothEnds](https://github.com/Magicalliuning/math-research-supplements/blob/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303/BothEnds.lean).

## Remaining step

The equivalence in `delay_criterion` permits one terminal test word z per target width r. For some phase covering all words of width r+|z| with bounded positive delay, every such recurring window ending in z with legal initial digit must recur at a smaller delay whenever its delay lies in [1,40(r+|z|)²+r+|z|]. Minimizing delay then forces zero. This decrease remains open. The paired length obstruction is a separate sufficient test.

## Replay

Use the pinned [parent directory](https://github.com/Magicalliuning/math-research-supplements/tree/010c8b3785f46cb6a527556ace0b61fff2993c91/increments/erase303) with its source credits and `prepare.py`. The local eligibility criterion and Rich equivalence are from [@Ho2ru's notes](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933). In a fresh copy put the three Lean files next to Near.lean, with the Lean 4.33.1 Mathlib environment active.

```bash
set -e
python3 prepare.py
mkdir out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
for f in Prior Lift Suffix Growth Marker Near Rows Trim Least Stable HeadDelay PeriodicHeads LengthPairs
do
  lean -j1 -R . -o "out/$f.olean" "$f.lean"
done
```

The author recompiled the three new modules using read-only previously checked dependencies with source hashes verified. Axiom reports use only propext, Classical.choice and Quot.sound. No resolution of the [surjectivity question](https://lefttosolve.com/p/oeis-a303462.R1.H2) is claimed.
