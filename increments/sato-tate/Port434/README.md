# Replay the D01 integral CM table with Lean 4.34.1

The companion project [serre-uniformity at 43fbec4](https://github.com/Magicalliuning/math-research-supplements/tree/43fbec4d98ce344d42b4e6a0eac1230ba3e479fb/increments/serre-uniformity) by Liuning Peng was verified with Lean 4.36.0. Its three numerical modules are MIT licensed. This patch adapts two of them to Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, the revision required for the F387 bridge. It normalizes casts in the two Horner comparisons and fixes the real type of the period in the Euler product.

Use an empty scratch directory containing a copy of the pinned `SerreUniformity` folder. After building the parent Mathlib project, set `ST` to the absolute path of the sato-tate directory, and run the following in the scratch directory.

```sh
git apply --no-index --unidiff-zero "$ST/Port434/CM.patch"
export LEAN_PATH="$PWD:$(cd "$ST" && lake env printenv LEAN_PATH)"
for f in FixedPoint CMIntervals IntegralTable; do
  lean -j1 -o "SerreUniformity/$f.olean" "SerreUniformity/$f.lean" || exit 1
done
lean -j1 "$ST/Port434/Audit.lean"
```

The recorded check used the Lean 4.34.1 binary directly with cached dependencies. The patch was separately reapplied to fresh sources at the named commit and compared byte for byte to the verified sources. The source emits style warnings. The resulting table assumes the modular invariant is an integer and that the discriminant and the signed parameter meet the listed conditions.
