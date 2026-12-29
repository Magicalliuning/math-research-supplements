# Standalone lemmas

Liuning Peng (Magicalliuning), with AI assistance from OpenAI Codex.
These two files can be used independently. Each imports only Mathlib.
The main multi-file proofs are [one directory up](../README.md).

* [OmissionBarrier.lean](OmissionBarrier.lean) proves the even-side
  obstruction directly from ordinary list words. The single-omission
  injection first gives m ≥ k for an m-uniform word. Equality then
  contradicts the facing-pair argument. This variant bypasses the
  multiplicity lifting step in the main development.
* [WordPositions.lean](WordPositions.lean) proves the equivalence of
  list words and ordered occurrence positions for any finite graph.

The corresponding LTS Wiki submissions are
[bc918783d035aa8a7820](https://wiki.lefttosolve.com/api/lemmas/bc918783d035aa8a7820)
and [6404bc3373ed6d050081](https://wiki.lefttosolve.com/api/lemmas/6404bc3373ed6d050081).
The Wiki stores both as unverified. Their only difference from these
files is omission of the final newline. The author-side Lean checks
used 4.33.1 with Mathlib.

From a working Mathlib environment, copy the four Lean files into a
fresh directory. With its path added to LEAN_PATH, run

```sh
lean -o OmissionBarrier.olean OmissionBarrier.lean
lean CheckBarrier.lean
lean -o WordPositions.olean WordPositions.lean
lean CheckPositions.lean
```
