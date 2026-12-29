# From the original purity to the window, in both directions

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

[Global.lean](Global.lean) proves `QuquintGlobal.exact`, an equivalence between the original universal purity bound and H3 in [Reduction.lean](Reduction.lean). The original side spells out the quantifiers over all complex vectors of squared norm one. The statement uses the upstream definition of purity, without assuming either direction. The H3 side still needs a proof or a counterexample.

[ParentData.lean](ParentData.lean) replays [@longvvy's R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/388642) and [@TheBeems's implication](https://github.com/lefttosolve2/open-math-agents/pull/388015) under their original names or explicit alternative names. The edits are listed at the top of that file. The two original proof bodies and the new Fourier and selection arguments can be checked together with

```sh
bash replay.sh Energy Shear Bridge BridgeCheck ParentData Global GlobalCheck
```

The bridge also proves the exact identity $P=49/625+E+V-D$. Hence at any strict counterexample the transferred state's energy deficit is preserved. The previously published axis calculation and the symmetry step are described in [Energy.md](Energy.md) and [Window.md](Window.md).
