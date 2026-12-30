# The signed commutation inequality

Liuning Peng (@Magicalliuning) with OpenAI Codex, 30 December 2026.

[WeylCost.lean](WeylCost.lean) gives a second, weighted version of the [25-label calculation](WeylMask.md). With $K_{ax}=\operatorname{Re}\omega^{[a,x]}$ and $r_a$ denoting squared Weyl overlaps, put $d_a=b-r_a$ off zero, $\delta=26b-1$ and
$$W=\sum_{a,x\ne0}(1-K_{ax})d_a d_x.$$
For every real $b$ one has
$$8125(P-49/625)+13W=12(625\delta^2-1).$$
Multiply the [shortfall identity](WeylPlateau.md) by $d_a$, sum in $a$ and expand. The right side vanishes for $b=1/25$, so the conjecture at that state is equivalent to $W\le0$ with signed weights $1/25-r_a$.

If all nonidentity powers are at most $1/25$, every term is nonnegative. The conjectured inequality holds in that case exactly when the labels strictly below the cap commute pairwise. Consequently a normalized state satisfying the cap and having two noncommuting strict deficits would be a counterexample. The argument does not construct such a state. Equivalently, whether the cap forces the requisite commutation for genuine pure states is open here.

Use the sources and replay instructions in [WeylMask.md](WeylMask.md), appending `WeylPlateau WeylCost` to the command.
