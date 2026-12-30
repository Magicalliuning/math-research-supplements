import BernsteinCore

/-! Universal multi-block staged verifier extending `BernsteinCore` to arbitrary `dims : List Nat`
(e.g. `[6, 2, 2, 2, 2, 2, 2, 2, 2, 2]`, `[7, 7, 4]`, `[7, 7]`, `[7, 7, 7, 7, 7, 7, 4]`, `[14]`
used across all 8 projection certificate tables of `a22886/checks/prefixes.py`:
`six`, `eight`, `strip`, `adaptive`, `outer`, `ext1`, `ext2`, `ext3`).

Zero Mathlib imports; proves `BernsteinCore.SectionOK` directly so all existing
`BernsteinSoundness.lean` theorems apply unmodified! -/

namespace Qutrit.BernsteinCore
namespace Ext

/-- Stage 3 (per control point `(k, m)`): verify all `1×1` and `2×2` blocks directly and match
every `d ≥ 3` block against precomputed `(sh, B)` via `flatToUpperChecked`. -/
def checkRowStageB : List Nat → List S → List Nat → List (List (List Nat)) → Bool
  | [], [], [], [] => true
  | 1 :: ds, a :: rest, shs, Bs =>
    checkBlock1 a && checkRowStageB ds rest shs Bs
  | 2 :: ds, a :: b :: c :: rest, shs, Bs =>
    checkBlock2 a b c && checkRowStageB ds rest shs Bs
  | (d' + 3) :: ds, flat, sh :: shs, B :: Bs =>
    match flatToUpperChecked sh (d' + 3) (d' + 3) flat with
    | some (B', rest) => (B' == B) && checkRowStageB ds rest shs Bs
    | none => false
  | _, _, _, _ => false

/-- Stage 4 (per control point `(k, m)`): verify `checkMatNat d L B = true` for every `d ≥ 3`
block in `dims`. -/
def checkRowStagePD : List Nat → List (List (List Nat)) → List (List (List Nat)) → Bool
  | [], [], [] => true
  | 1 :: ds, Ls, Bs => checkRowStagePD ds Ls Bs
  | 2 :: ds, Ls, Bs => checkRowStagePD ds Ls Bs
  | (d' + 3) :: ds, L :: Ls, B :: Bs =>
    checkMatNat (d' + 3) L B && checkRowStagePD ds Ls Bs
  | _, _, _ => false

theorem blocksPD_of_rowStage :
    ∀ (dims : List Nat) (flat : List S) (shs : List Nat)
      (Ls Bs : List (List (List Nat))),
      checkRowStageB dims flat shs Bs = true →
      checkRowStagePD dims Ls Bs = true →
      BlocksPD dims flat
  | [], [], [], [], [], _, _ => trivial
  | 1 :: ds, a :: rest, shs, Ls, Bs, hB, hPD => by
    simp only [checkRowStageB, Bool.and_eq_true] at hB
    simp only [checkRowStagePD] at hPD
    exact ⟨hB.1, blocksPD_of_rowStage ds rest shs Ls Bs hB.2 hPD⟩
  | 2 :: ds, a :: b :: c :: rest, shs, Ls, Bs, hB, hPD => by
    simp only [checkRowStageB, Bool.and_eq_true] at hB
    simp only [checkRowStagePD] at hPD
    exact ⟨hB.1, blocksPD_of_rowStage ds rest shs Ls Bs hB.2 hPD⟩
  | (d' + 3) :: ds, flat, sh :: shs, L :: Ls, B :: Bs, hB, hPD => by
    simp only [checkRowStageB] at hB
    simp only [checkRowStagePD, Bool.and_eq_true] at hPD
    cases hfl : flatToUpperChecked sh (d' + 3) (d' + 3) flat with
    | none => rw [hfl] at hB; exact Bool.noConfusion hB
    | some pr =>
      rcases pr with ⟨B', rest⟩
      rw [hfl] at hB
      simp only [Bool.and_eq_true] at hB
      have hBeq : B' = B := beq_iff_eq.mp hB.1
      subst hBeq
      exact ⟨sh, B', L, rest, hfl, hPD.1, blocksPD_of_rowStage ds rest shs Ls Bs hB.2 hPD.2⟩
  | [], _ :: _, _, _, _, hB, _ => by simp [checkRowStageB] at hB
  | [], [], _ :: _, _, _, hB, _ => by simp [checkRowStageB] at hB
  | [], [], [], _, _ :: _, hB, _ => by simp [checkRowStageB] at hB
  | [], [], [], _ :: _, [], _, hPD => by simp [checkRowStagePD] at hPD
  | 0 :: _, _, _, _, _, hB, _ => by simp [checkRowStageB] at hB
  | 1 :: _, [], _, _, _, hB, _ => by simp [checkRowStageB] at hB
  | 2 :: _, [], _, _, _, hB, _ => by simp [checkRowStageB] at hB
  | 2 :: _, [_], _, _, _, hB, _ => by simp [checkRowStageB] at hB
  | 2 :: _, [_, _], _, _, _, hB, _ => by simp [checkRowStageB] at hB
  | (_ + 3) :: _, _, [], _, _, hB, _ => by simp [checkRowStageB] at hB
  | (_ + 3) :: _, _, _ :: _, _, [], hB, _ => by simp [checkRowStageB] at hB
  | (_ + 3) :: _, _, _ :: _, [], _ :: _, _, hPD => by simp [checkRowStagePD] at hPD

/-- Stage 3 across all `(k, m)` in `[0, nx+1] × [0, ny+1]` for arbitrary `dims : List Nat`. -/
def checkStageBMulti (dims : List Nat) (nx ny : Nat) (X0 X1 : List (List Nat))
    (p0s p1s : List StageYEval)
    (shs : List (List Nat)) (Bs : List (List (List (List Nat)))) : Bool :=
  checkForRange (ny + 2) fun m =>
    match p0s[m]?, p1s[m]? with
    | some p0, some p1 =>
      checkForRange (nx + 2) fun k =>
        let idx := Nat.add (Nat.mul k (Nat.add ny 2)) m
        match shs[idx]?, Bs[idx]? with
        | some shRow, some BRow =>
          checkRowStageB dims (evalFlatKM nx k X0 X1 p0 p1) shRow BRow
        | _, _ => false
    | _, _ => false

/-- Stage 4 across all `total = (nx + 2) * (ny + 2)` control points for arbitrary `dims`. -/
def checkStagePDMulti (dims : List Nat) (total : Nat)
    (Ls Bs : List (List (List (List Nat)))) : Bool :=
  checkForRange total fun idx =>
    match Ls[idx]?, Bs[idx]? with
    | some LRow, some BRow => checkRowStagePD dims LRow BRow
    | _, _ => false

/-- Universal multi-block staged verifier proving `SectionOK` for any `dims : List Nat`! -/
theorem sectionOK_multi {N a c h nx ny : Nat} {dims : List Nat}
    {r00 r01 r10 r11 : List S} {entries : Entries}
    {X0 X1 Y0 Y1 : List (List Nat)}
    (hX0 : axisNat N a h 0 nx = X0) (hX1 : axisNat N a h 1 nx = X1)
    (hY0 : axisNat N c h 0 ny = Y0) (hY1 : axisNat N c h 1 ny = Y1)
    {c00 c01 c10 c11 : CornerEval}
    (hc00 : evalCorner r00 entries = c00) (hc01 : evalCorner r01 entries = c01)
    (hc10 : evalCorner r10 entries = c10) (hc11 : evalCorner r11 entries = c11)
    (p0s p1s : List StageYEval)
    (hp0 : ∀ m, m < ny + 2 → p0s[m]? = some (evalStageY ny m Y0 Y1 c00 c01))
    (hp1 : ∀ m, m < ny + 2 → p1s[m]? = some (evalStageY ny m Y0 Y1 c10 c11))
    (shs : List (List Nat)) (Bs Ls : List (List (List (List Nat))))
    (hB : checkStageBMulti dims nx ny X0 X1 p0s p1s shs Bs = true)
    (hPD : checkStagePDMulti dims ((nx + 2) * (ny + 2)) Ls Bs = true) :
    SectionOK N a c h nx ny dims r00 r01 r10 r11 entries := by
  intro k m hk hm
  have hm_ok := checkForRange_sound (ny + 2) _ hB m hm
  rw [hp0 m hm, hp1 m hm] at hm_ok
  have hk_ok := checkForRange_sound (nx + 2) _ hm_ok k hk
  dsimp only at hk_ok
  let idx := Nat.add (Nat.mul k (Nat.add ny 2)) m
  have hidx_lt : idx < (nx + 2) * (ny + 2) := by
    have hk' : k + 1 ≤ nx + 2 := hk
    have hmul : k * (ny + 2) + (ny + 2) ≤ (nx + 2) * (ny + 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (ny + 2) hk'
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (k * (ny + 2))) hmul
  have hpd_ok := checkForRange_sound ((nx + 2) * (ny + 2)) _ hPD idx hidx_lt
  cases hsh : shs[idx]? with
  | none => rw [hsh] at hk_ok; exact Bool.noConfusion hk_ok
  | some shRow =>
    cases hBi : Bs[idx]? with
    | none => rw [hsh, hBi] at hk_ok; exact Bool.noConfusion hk_ok
    | some BRow =>
      cases hLi : Ls[idx]? with
      | none => rw [hLi] at hpd_ok; exact Bool.noConfusion hpd_ok
      | some LRow =>
        rw [hsh, hBi] at hk_ok
        rw [hLi, hBi] at hpd_ok
        dsimp only at hk_ok hpd_ok
        rw [evalControlsFlat_staged hX0 hX1 hY0 hY1 hc00 hc01 hc10 hc11 rfl rfl]
        exact blocksPD_of_rowStage dims _ shRow LRow BRow hk_ok hpd_ok

#print axioms sectionOK_multi
end Ext
end Qutrit.BernsteinCore
