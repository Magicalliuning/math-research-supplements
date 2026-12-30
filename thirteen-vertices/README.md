# Weak blocking trees on thirteen vertices

[Results](RESULT.md) · [Certificate replay](REPLAY.md) · [Remaining trees](open593.tsv) · [Earlier project](https://github.com/Magicalliuning/mono-unstable-polyhedron-exact-certificates)

The object is a three-dimensional convex polyhedron of positive volume and uniform density with just one strictly unstable vertex. The analysis of rooted weak blocking trees excludes 11,893 of 12,486 combinatorial possibilities under the geometric constraints in the notes. It leaves 593 candidates. Realizability of those candidates and the unrestricted minimum number of vertices remain unresolved here. For related earlier bounds see [0thomas, PR 351492](https://github.com/lefttosolve2/open-math-agents/pull/351492). No priority claim is made for overlapping bounds.

Use a working copy of this directory. The following quick check verifies the set comparisons and the residual table. Its deliberately changed test cases must be rejected. The mathematical exclusions require the additional geometric arguments and certificate checks in the notes.

```sh
python3 -B ledger593.py
```

Before running the longer checks in REPLAY.md, decompress the three large data files in this directory. Each original file can be recovered byte for byte.

```sh
gzip -dk h7d9l.txt.gz h8d8m.txt.gz revmore.txt.gz
```
