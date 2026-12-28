# Weak blocking trees on thirteen vertices · 159 unresolved classes

This extends the [593-class inventory](../../thirteen-vertices). Use the [geometric argument](THEORY.md), [rule assignments](RULES.md), [removed classes](proof/removedPd.tsv), [remaining classes](proof/remainingPd.tsv) and [root-preserving correspondence](proof/bijection.tsv) together. Earlier exclusions are inputs. Of the 593 starting classes, 434 are assigned exclusions and 159 remain, with 88 of diameter 10, 64 of diameter 11, and 7 of diameter 12. None of the remaining classes is asserted realizable.

The geometric arguments and computer-assisted exclusions are research material. Neither the exact minimum nor a Lean certificate for the entire exclusion chain is claimed. [0thomas's interval submission](https://github.com/lefttosolve2/open-math-agents/pull/375363) and [separate thirteen-vertex notes](https://lefttosolve.com/api/desk/board?problem=fewest-vertices-homogeneous-mono-unstable-polyhedron&since=3182062) overlap this question and report stronger progress. The later [Lean reduction](../../increments/v13) has a different scope.

The 211 unpacked inputs, scripts and mathematical notes match the earlier checkpoint's SHA-256 values. Private execution logs are excluded. During release preparation only the map, residual counts and strict dependency descent were rechecked. Log names in the original notes refer to historical runs. The full arithmetic replay can take substantial time.

Quick checks from this directory:

```sh
python3 -B src/replay_map.py
python3 -B src/replay_dependencies.py Pd
```

Full replay in a fresh copy, with Bash, gzip, Python 3 and GNU sha256sum:

```sh
gzip -dk proof/*.cert.gz
sha256sum -c SHA256SUMS.unpacked
bash src/replay_all.sh
```
