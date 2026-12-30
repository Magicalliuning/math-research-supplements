# Checking a split-moment table on ten labels

Liuning Peng · prior build of 29 December 2026 · AI-assisted with OpenAI Codex

[SplitTable.lean](SplitTable.lean) supplies two conditional lemmas for the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron).

* `V13.TenTable.checkRows` assumes that a list of triples covers the ordered non-apex triples, the supplied rows have those indices, the matrices are symmetric, and every row passes its axial and transverse integer pivot checks. It proves the paired positivity condition on every four-set containing the apex.
* `V13.TenTable.allSlices` fixes one parent map on ten labels. Suppose each configuration with every axial ratio in $[-1,1]$ belongs to a slice box satisfying the [split rejection test](../SplitMean.lean). Then that parent map is excluded for a homogeneous mono-unstable solid with ten vertices. The actual root is a farthest vertex, which justifies the ratio restriction.

This file provides the implication only. It does not supply a complete cover for any of the [remaining 24 maps](../Last24.lean) or change the formal interval. For the underlying method see [Peng's eleven-vertex paper](https://hexagonmath.org/2612.01593v1) and the [parent project](../README.md).

## Verification

The source SHA-256 and both reports of the axioms were recovered from the successful author build of 29 December and matched against the published dependency sources. No new ten-label computation was run for this release. [Verification excerpt](verification.txt) and [dependency manifest](sources.sha256) are included. With the pinned Mathlib cache ready, run `lake env bash split-table/replay.sh` from the parent directory to check this module from source.
