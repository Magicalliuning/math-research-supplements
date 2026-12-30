# Recovering the plane from 600 maximum powers

Liuning Peng (@Magicalliuning), with OpenAI Codex, 30 December 2026.

[WeylPlateau.lean](WeylPlateau.lean) concerns a normalized pure state on two ququints. Write $r_x$ for the squared magnitude of its Weyl expectation. Suppose $b$ is an upper bound for every nonidentity power. Write $d_x=b-r_x$ for $x\ne0$ and $\delta=26b-1$.

Fourier self-duality gives
$$\sum_{x\ne0} d_x=24\delta,\qquad
\sum_{x\ne0}(1-K_{ax})d_x=25(\delta-d_a)\quad(a\ne0),$$
where $K_{ax}=\operatorname{Re}\omega^{[a,x]}$. In particular $r_a+25b\ge1$.

Now suppose **at least 600** nonidentity powers are equal to $b$. If $b=1/26$ all 624 nonidentity powers coincide. Otherwise exactly 24 nonidentity powers are smaller than $b$. Each is $1-25b$, and those 24 labels together with zero form a self-polar plane. Indeed, the 24 remaining deficits are at most $\delta$ and sum to $24\delta$, so all equal $\delta>0$. The second identity forces all pairs of their labels to commute. The cardinality then gives self-polarity.

This conclusion identifies the plane without any stationarity or previously specified basis. Compare [the earlier stationary constraint](https://gist.github.com/Magicalliuning/01e72e7dcb8ff2110872afd0c1c6948b/5dd21d447f712c2f946793fe4068d18871be949a) under a given Lagrangian and constant exterior magnitudes. The present argument does not prove the existence or impossibility of a pure state with any prescribed plateau. It does not resolve the unrestricted purity bound.

See [WeylMask.md](WeylMask.md) for definitions, references and replay, appending `WeylPlateau` to that command.
