# Universal `t`-terminal no-self-nesting theorem for reliability-preserving gadgets

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 47, 29 December 2026 (UTC+8).

This establishes a completely general, host-independent **no-self-nesting obstruction** for arbitrary `t`-terminal reliability-preserving substitution gadgets `(F₁, b₁) ↦ (F₂, b₂)` in [Philip Weiss's problem](https://mathoverflow.net/questions/516850), generalizing the 2-terminal conic height-growth analysis of [Nested.lean](Nested.lean) to **every `t : ℕ`**, **every host**, and **every outer attachment pattern** (including arbitrary extra edges between terminals of `F₁`). **The full unbounded-order conjecture remains open.**

## What is proved

One new standalone Lean 4.33.1 module ([NoSelfNesting.lean](NoSelfNesting.lean)), depending **only** on [Core.lean](Core.lean), proves:

1. **`touchCount_singleton_eq_connectingCount`** and **`touchCount_eq_sum_stateCount`**: for any boundary `B : Finset (Fin n)`, defines the boundary-touching count `touchCount G B = |{H ≤ G : ∀ v, ∃ b ∈ B, H.Reachable v b}|`, shows `touchCount G {r} = connectingCount G`, and decomposes `touchCount G (univ.image b)` as the exact sum of terminal-connectivity state counts `stateCount G b R` over all `R : Fin t → Fin t → Bool` (yielding `reliabilityTwin_touchCount_eq`: reliability twins necessarily have identical total boundary-touching reliability).
2. **`exists_separating_touch`** (rooted separating forest lemma): every graph `F` with `TouchesBoundary F B` contains a spanning subgraph `T ≤ F` touching `B` in which no two distinct vertices of `B` are connected, proved directly by minimal-edge descent.
3. **`selfNesting_touchCount_le`**, **`selfNesting_touchCount_gap`**, and **`selfNesting_touchCount_lt`**: whenever `(F₁, B₁)` embeds into `(F₂, B₂)` as a `SelfNesting` (no edges of `F₂` outside `emb(F₁)` are incident to any strictly internal vertex `emb x` with `x ∉ B₁`, and `B₂` contains no strictly internal vertex of `F₁`), boundary-touching reliability cannot increase; if moreover `TouchesBoundary F₁ B₁`, `n₁ < n₂`, and `B₂.card ≤ B₁.card`, then
   `touchCount F₂ B₂ * 2 ^ |E(F₁)| + 2 ^ |E(F₁)| ≤ touchCount F₁ B₁ * 2 ^ |E(F₂)|`
   (i.e. `R_touch(F₂, B₂) ≤ R_touch(F₁, B₁) - 2 ^ (-|E(F₂)|) < R_touch(F₁, B₁)`).
4. **`no_self_nesting_reliability_twin`**: NO two `t`-terminal reliability twins `(F₁, b₁)` and `(F₂, b₂)` with `n₁ < n₂` and `TouchesBoundary F₁ (univ.image b₁)` can self-nest.
5. **`selfNesting_singleton_rel_lt`** and **`no_self_nesting_half_cut_vertex`**: `t = 1` corollaries showing strict all-terminal reliability drop across any strict cut-vertex extension and proving `2 * connectingCount F₂ < 2 ^ |E(F₂)|` (hence `¬ IsHalfConnected F₂`) for every strict cut-vertex extension `F₂` of a half-connected graph `F₁`.

## Verification

Author-side clean replay of `Core.lean` and `NoSelfNesting.lean` from an empty output directory on `DESKTOP-3AICI8F` with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all 10 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [no-self-nesting-verification.txt](no-self-nesting-verification.txt). No independent review or upstream merge is claimed.
