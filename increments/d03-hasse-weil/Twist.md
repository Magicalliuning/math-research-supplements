# Cyclotomic twist at good places

[Twist.lean](Twist.lean) builds a continuous representation by twisting the original Tate action by the inverse cyclotomic character. At an unramified place the character gives the residue cardinality. The matrix of inverse Frobenius in the twisted action is the adjugate of the matrix of arithmetic Frobenius before the twist. In dimension two this preserves the characteristic polynomial.

The determinant computation is needed only at good places. In particular this comparison makes no assumption about the determinant of a bad-place Frobenius. The file also proves the transformation rule for an integral eigenvector.

Use [the original environment](Replay.md), then compile [OneVector](OneVector.md) and [Cyclotomic](Cyclotomic.md). Run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Twist.olean" Twist.lean`.
