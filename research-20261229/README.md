# Research notes and reproducible checks · 29 December 2026

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782)

These working papers and computational supplements record partial results. None of the general open problems below is claimed solved here. Statements already present in the literature or in earlier project releases retain their original credit. AI assistance was used in research, proofs, code and editing. This deposit has not been peer reviewed.

| Subject | Material | Scope |
|---|---|---|
| Quadratic assignment | [Simultaneous symmetries](assignment/同时保分统一定理.md) · [exact checks](assignment/check.py) | A manuscript on two symmetry criteria, arithmetic weights and sharp six-point examples. See the separately versioned [Lean development](../increments/qa) for the formalized scope. |
| Homogeneous polyhedra | [Thirteen vertices](thirteen) | A computational extension from 593 to 159 unresolved rooted tree shapes. It requires the earlier geometric exclusions. |
| Couplings and graph reliability | [Earlier Lean sources and notes](geometry-graphs) | Finite witness reductions, geometric constructions, counting lemmas and tests. The historical build covers a specified subset. |
| Complete mixability | [Convex bodies](supplements/B-凸体混合) | Coordinate domination, several radii, stability, and a discrete reduction. The notes retain the hypotheses on each family. |
| Half-connected graphs | [Nonempty repeated templates](supplements/A-半连通图/重复块障碍.md) | A structural restriction on a construction method. The nonempty-template hypothesis is explicit in this revision. |
| Random clusters | [Width reduction](supplements/C-随机簇/宽链归约.md) · [corrections](supplements/C-随机簇/宽链归约-修订说明.md) | The two-sample error bound and the nontrivial skeleton restriction have been corrected in the text. The general sign question remains open. |
| Star edge colouring | [Gluing](supplements/F-星边着色/01-边界与粘合.md) · [Halin replacement](supplements/F-星边着色/02-七叶替换与无限族.md) · [two-edge cuts](supplements/F-星边着色/04-六色二边割归约.md) | Restricted constructions and a proposed reduction. These notes do not assert a solution for every cubic Halin graph or every subcubic multigraph. |

## Checking the release

Check the packaged files with `sha256sum -c SHA256SUMS` from this directory. The following are small exact checks reproduced during preparation. They test particular calculations and do not certify the general proofs.

```sh
python3 -B assignment/check.py
python3 -B supplements/A-半连通图/check.py
python3 -B supplements/B-凸体混合/check_bounds.py
python3 -B supplements/C-随机簇/check.py
python3 -B supplements/F-星边着色/F1-Halin五色/verify_f1.py
```

The manuscripts are in Chinese. Relative references to historical build and search logs are descriptive. The raw run logs are excluded. Newer formal results are published separately under [increments](../increments).
