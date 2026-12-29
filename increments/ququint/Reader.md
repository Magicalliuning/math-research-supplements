# Two ququints — verified reductions and restricted bounds

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). Lean 4.33.1 and matching Mathlib.

The [universal lower bound](https://arxiv.org/html/2607.07197v1#S4.E59) $P\ge49/625$ is open. The phase space here is $(\mathbb Z/5)^2$ with its dual. A cyclic order-25 displacement system would be a different problem.

## A concrete family

Write $m$ for the array below, using any nonnegative value at the star and normalizing the magnitudes in Euclidean norm.

$$
\begin{pmatrix}
*&0&0&0&0\\
0&2&6&5&4\\
0&5&5&3&4\\
0&4&2&5&4\\
0&3&3&2&6
\end{pmatrix}.
$$

All complex phases may vary independently. The following results concern the actual purity of normalized inputs.

| Magnitude condition | Proved bound | Proof |
|---|---|---|
| Star equal to 4 before normalization | $P\ge140631233393043/1792717940250000$ | [Integer certificate](Seventeen.md) |
| Any nonnegative star, also the point-mass limit | $P>49/625+1/250000$ | [One-parameter certificate](OriginFamily.md) |
| Distance at most $1/7000$ from the fixed array with star 4 | $P>49/625+1/10^6$ | [Fixed-array neighbourhood](Neighbourhood.md) |
| Distance at most $1/100000$ from any member of the family | $P>49/625+9/10^7$ | [Family neighbourhood](FamilyBall.md) |

Both neighbourhoods allow new nonzero entries. [Reweighting](Reweight.md) gives a computable bound for other weights on the same support without guaranteeing a positive margin. The [row Gram obstruction](Relaxation.md) exhibits a full-support array where the displayed relaxation alone cannot certify the conjecture.

## Global equivalences and sufficient tests

* [The parent bridge](Global.md) connects the original quantifiers and the merged R2.H1 proof to [the minimum-axis window](Window.md). The [joint reduction](Joint.md) also retains criticality, second variations, a low three-direction sum and a regular displacement row on a single state.
* [The one-direction parametrization](Cycle.md) determines 176 of 576 off-axis terms from a single complex product vector. [Four evaluations](FourSamples.md) remove one continuous phase. [Sixteen evaluations and a quartic test](TwoPhases.md) remove a second. The remaining test still quantifies over product vectors and two phases.
* [Three directions](Selection.md) give a stronger, open sufficient target involving 300 Weyl powers. The proportional [two-direction version](PairWitness.md) is false.
* [Independent modulation sectors](PhaseArc.md), [partial alignment](PartialAlignment.md) and [two generators](Generators.md) give lower bounds for other restricted families. Their hypotheses need to be checked separately.

## What the measurements determine

The same 17-site example gave a [pair with identical populations and axial product data](Coarse.md) but different off-axis energies. A [single common scalar](Scalar.md) certifies the threshold for all states sharing that value. The subsequent all-phase result above dispenses with the scalar for those magnitudes.

[Phase recovery](PhaseRecovery.md) and the [binary mask test](MaskTest.md) give exact determination criteria on any finite abelian group. [The two-shift theorem](TwoEdges.md) distinguishes full support from a sparse support. [The finite mean formula](MeanEnergy.md) gives a two-sided interval for arbitrary measured data, and [the transfer identity](ThresholdCheck.md) isolates the remaining threshold on unmeasured shifts.

## The phase constraint behind the energy

[The integration test](Integration.md) uses the symmetry and increment laws for a complete third-difference table plus one equality of periods. [The obstruction class](AngleEnergy.md) is a five-torsion element. Rewriting the actual off-axis energy in these coordinates yields a further equivalence to the global question. [One symmetric table at the origin](OriginTriple.md) suffices. The angular inequality remains open.

## Reproduction and attribution

Each linked note specifies a replay order. Run the given command from this directory in an environment with Lean and Mathlib on the search path. The chain uses local copies of upstream definitions without the open theorem. The two upstream proofs in [ParentData.lean](ParentData.lean) are credited to [@longvvy](https://github.com/lefttosolve2/open-math-agents/pull/388642) and [@TheBeems](https://github.com/lefttosolve2/open-math-agents/pull/388015), with statement definitions by @cgaray. The basis selection was motivated by [note #3308705](https://lefttosolve.com/api/desk/board?problem=two-ququint-maximal-stabilizer-entropy&since=3308704). The two reduction submissions are [R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/pull/400073) and [R3](https://github.com/lefttosolve2/open-math-agents/pull/400576). Their platform status is independent of the local checks.
