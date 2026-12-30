# Exact readout in the commuting case

Liuning Peng (@Magicalliuning), with OpenAI Codex, 30 December 2026.

[WeylPlane.lean](WeylPlane.lean) evaluates the maximizing vector in the [exterior variational reduction](MaskReduction.md) whenever the omitted set $A$ consists of 24 mutually commuting nonzero labels. The bound for arbitrary states remains open.

For $r$ the squared Weyl overlaps, set $B=V\setminus A$, $Z=A\cup\{0\}$ and
$$q=25-\sum_{b\in B} r_b,\qquad z_a=\sum_{b\in B} K_{ab} r_b .$$
The identity label belongs to $B$ and contributes one. Both $q$ and $z$ can be read from $B$ alone.

Because $K_{AA}$ is the all-ones matrix $J$ and $J^2=24J$, the inverse of $25I-J$ is $(I+J)/25$. Thus
$$r_a=(z_a+q)/25,\quad u_a=(z_a+26q)/625\qquad(a\in A).$$
The test vector $u$ makes the score exactly $25P$. The remaining inequality on this branch becomes
$$50q\le625\sum_{b\notin Z}(r_b-1/25)^2+\sum_{a\in A}z_a^2+26q^2.$$

When $P\le49/625$ and $q<19/1875$, the [commutation penalty](WeylMask.md) forces this branch for any choice of 24 nonidentity labels with that total. The test does not require that they be identified in advance as a particular stabilizer basis.

Source and replay follow [WeylMask.md](WeylMask.md), appending `WeylPlane` to the command. The checks at the end of the file audit the exact formula, equivalence and maximizing vector.
