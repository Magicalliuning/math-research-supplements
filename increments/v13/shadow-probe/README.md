# Equal projections of the labels and equal height integrals can hide different unstable vertices

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

[ShadowProbe.contrast](ShadowProbe.lean) gives a scope check for projection arguments in the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). The example concerns the status of one vertex of a five-vertex solid. It makes no change to the bounds on the minimum.

Keep the three base points $(0,0,0),(6,0,0),(-6,12,0)$ fixed. Add two more points.

| Solid | Fourth point | Fifth point | Uniform volume centroid | Is the origin unstable? |
| --- | --- | --- | --- | --- |
| First | $(1,4,2)$ | $(-1,4,-1)$ | $(1/12,4,1/4)$ | Yes |
| Second | $(1,4,-1)$ | $(-1,4,2)$ | $(-1/12,4,1/4)$ | No |

Lean verifies the full-dimensional hulls, their exact extreme points and the strictly local boundary test. In every horizontal direction the projected coordinate of **each label** is identical in the two examples. The volumes agree. Even the volume integrals of $h(z)$ agree for **every continuous function of height** $h$. To see this, split each solid at the common base. On the top tetrahedra both the Jacobian and the height as a function of the reference simplex coordinates are the same. The same holds on the bottom tetrahedra. The weights of the two projected apex positions in the horizontal moment have changed.

At the origin the directional dot product toward $(6,0,0)$ is $-1/2$ for the first solid and $1/2$ for the second. All other vertex tests there are strictly negative for the first solid. Consequently these projection and height data cannot determine even that single unstable status. These are projections of the labels. Equality of the complete volume distributions in horizontal directions would already imply equality of their first moments.

The example uses [the existing tetrahedral integration library](../Exact.lean). The methodological idea of comparing two inputs with identical selected statistics was prompted by a scope test for the [OpenAI mathematical tools](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). No arithmetic cohomology or entropy result is assumed. For the reason the [two-branch criterion](../extreme/README.md) keeps the true spatial centroid, see also [Peng's earlier contact argument](https://gist.github.com/Magicalliuning/1bfffbfe55e4cc4ce089e20745abe5d4/c76f0fac665fd1941ce9b42207b2dfb040054823). No priority claim is made.

## Replay

With the [parent Mathlib cache](../lakefile.toml) ready, run `lake env bash shadow-probe/replay.sh` in the parent directory. [Source manifest](sources.sha256) and [author checks](verification.txt) are included. The new module was compiled into an empty output directory against the checked dependency build. The proof uses kernel evaluation for the integer checks.
