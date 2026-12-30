# Convex-body couplings and half-connected graphs

This is the source snapshot for two related sets of working notes. Directory [A](A) concerns distributional couplings, including [finite integer witnesses](A/EXACT_GRIDS.md) and [planar gauges](A/GAUGE_PERIMETER.md). Directory [B](B) concerns graph reliability, including [the counting method](B/STRUCTURE.md) and [extensions by one vertex](B/VERTEX.md). The [Lean sources](lean) include shared prerequisites and previously published modules so the imports can be resolved locally. A module count is not a theorem count.

The earlier cold build checked 155 modules. The files in [cold.sha256](cold.sha256) are the 154 modules that still match that recorded run exactly and form a closed set of imports apart from Mathlib. FullRange changed after the run and has been omitted from that list. Other modules are supplied as research sources, without a claim that this full snapshot has passed a single cold build. The older [extension package](../../half-connected) has its own verification instructions. Experimental examples and numerical searches are not proofs of the unrestricted claims.

Use Lean 4.33.1 with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its compiled dependencies on LEAN_PATH. Run from this directory. Both import-order checks were run during preparation. The historical build is documented by matching file digests, not by a new full replay.

```sh
python3 replay.py --historical --order-only
python3 replay.py --order-only
python3 replay.py --historical
python3 replay.py
```

The first two commands inspect the import graph. The latter two start clean builds and may take considerable time. No claim about the priority of an underlying theorem follows from its formalization.
