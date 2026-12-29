# Two-eigenvalue spectra of two qutrits

For a rank $p$ orthogonal projection $P$ on $\mathbb C^3\otimes\mathbb C^3$, the family is $(I+tP)/(9+pt)$ with $t\ge 0$. The endpoints below quantify over the entire unitary orbit. General spectra remain outside the result.

| p | Endpoint | Evidence |
|---|---|---|
| 2 | $\sqrt{2}$ | [BaseZ2.lean](lean/BaseZ2.lean), including the finite decomposition theorem |
| 4 | $(1+\sqrt{17})/4$ | [Wave.absolute4](lean/Wave456.lean), 5 native computation dependencies |
| 5 | Positive root of $r^3+2r^2-4r-4=0$ | [Wave.absolute5](lean/Wave456.lean), 19 native computation dependencies |
| 6 | 2 | [Wave.absolute6](lean/Wave456.lean), direct exterior-power argument with no native computation dependency |
| 7 | $2+2\sqrt{2}$ | [Written proof](rank-seven/PROOF7.md), [analytic calculation](rank-seven/HAND7.md) and exact rational checks |

## Credit and scope

This is a reconstruction and formalization project. Earlier endpoint work includes [Kuprel](https://isitsolved.com/journal/2612.01686/absolute-separability-for-singular-spectra-and-a-sharp-two) and [Kocupyr](https://hexagonmath.org/2612.02322v2) for rank two, and [SuEgg1207](https://isitsolved.com/journal/2612.01697/a-sharp-separability-bound-for-rank-two-subtractions-on-two) for the equivalent rank-two subtraction at rank seven. No claim of priority is made.

For ranks 4–6 see [Shiyun Peng's two-eigenvalue paper](https://hexagonmath.org/2612.04720) and [exterior-cube argument](https://isitsolved.com/journal/2612.01699/exterior-cubes-and-absolute-separability-for-rank-three). Shiyun Peng's [integer certificates and analytic cross-checks, v1.0.0](https://doi.org/10.5281/zenodo.25440494) supply the multipliers and mesh data. The data and text are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The converted inputs in [lean/input](lean/input) and interpolated coefficients in [CoreBeams.lean](lean/CoreBeams.lean) retain that attribution and license. The conversion uses decimal text, candidate rows, coverage hints and rational interpolation. No new optimization of those multipliers is claimed. The checks share data with the earlier work.

[Mathematical reduction](PROOF.md) · [Direct rank-six argument](SIX.md) · [Contact radii](CONTACT.md) · [Short decompositions](PRODUCTS.md) · [Spectral intervals](INTERVALS.md) · [Prescribed thresholds](TILTED.md)

## Verification and trust

The 187 modules listed in [modules.txt](modules.txt) were compiled and replayed with leanchecker in the archived run. Their hashes and the 39 finite inputs match that record. The additional 25 sources in [extensions.txt](extensions.txt) have individual build records and are outside that combined replay. The conjunction `Wave.all_three` uses 24 native computation dependencies in addition to the usual Lean axioms. The checks use the Lean native compiler and its toolchain. This limitation matters even when leanchecker succeeds.

Run `python3 replay.py two-qutrits` from the root for the core, or add `--extensions` to include the later modules. The full finite computations can take several hours. The rank-seven argument is a separate written proof. Its two local Python checks cover the scalar estimates and include negative controls.

```sh
python3 -B rank-seven/src/cert7_hand.py
python3 -B rank-seven/src/cert7.py
```

For the alternative integer check from this directory, put the original archive from the Zenodo record above at `external/zenodo.zip`. The extractor verifies the pinned source and takes only data. It does not run any code from the archive.

```sh
python3 -B src/archive.py --extract
python3 -B src/verify.py --method round
python3 -B src/verify.py --method det
```
