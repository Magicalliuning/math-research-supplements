import CutCap

/-! All terminals, including unbounded minimum cut. Counts are cast to ℚ.
There are no numerical approximations. -/
noncomputable section
open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ}

def MinCut (G : Graph n) (s t : Fin n) (r : ℕ) : Prop :=
  CutAtLeast G s t r ∧ ∃ S : Set (Fin n), s ∈ S ∧ t ∉ S ∧ (crossing G S).edgeSet.ncard = r

theorem exists_min (G : Graph n) (s t : Fin n) (hne : s ≠ t) :
    ∃ r, MinCut G s t r := by
  let L := Finset.univ.filter (fun S : Set (Fin n) => s ∈ S ∧ t ∉ S)
  have hl : L.Nonempty := ⟨{s}, by simp [L, Ne.symm hne]⟩
  obtain ⟨S, hS, hs⟩ := Finset.exists_min_image L (fun T => (crossing G T).edgeSet.ncard) hl
  have hp := (Finset.mem_filter.mp hS).2
  exact ⟨_, fun T h₁ h₂ => hs T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩),
    S, hp.1, hp.2, rfl⟩

theorem closed_cut (G : Graph n) (s t : Fin n) {r : ℕ} (h : MinCut G s t r) :
    2^r * connectingCount G + 2^G.edgeSet.ncard ≤ 2^r * 2^G.edgeSet.ncard := by
  obtain ⟨S, hs, ht, hr⟩ := h.2
  let K := crossing G S
  let L := G ⊓ Kᶜ
  let T := {H : Graph n | H ≤ G}
  let B := {H : Graph n | H ≤ L}
  let U := {H : Graph n | H ≤ K}
  let C := {H : Graph n | H ≤ G ∧ H.Connected}
  have hsum : connectingCount G + B.ncard ≤ 2^G.edgeSet.ncard := by
    have hd : Disjoint C B := by
      rw [Set.disjoint_left]
      intro H hc hb
      have hl : H ≤ L := hb
      have hsame : ∀ i j, H.Adj i j → (i ∈ S ↔ j ∈ S) := by
        intro i j he
        by_contra hne
        exact (hl he).2.2 ⟨(hl he).1,hne⟩
      exact ht ((propagate hc.2 (fun i => i ∈ S) hsame s t).mp hs)
    have sub : C ∪ B ⊆ T := by
      rintro H (hc|hb)
      · exact hc.1
      · exact le_trans (show H ≤ G ⊓ Kᶜ from hb) inf_le_left
    change C.ncard + B.ncard ≤ _
    rw [← Set.ncard_union_eq hd, ← all_count]
    exact Set.ncard_le_ncard sub
  have hprod : 2^G.edgeSet.ncard ≤ 2^r * B.ncard := by
    rw [← all_count, ← hr, ← all_count, ← Set.ncard_prod]
    apply Set.ncard_le_ncard_of_injOn (fun H => (H ⊓ K, H ⊓ Kᶜ))
    · intro H hH
      exact ⟨show H ⊓ K ≤ K from inf_le_right,
        show H ⊓ Kᶜ ≤ G ⊓ Kᶜ from inf_le_inf (show H ≤ G from hH) le_rfl⟩
    · intro H _ J _ he
      have h₁ : H ⊓ K = J ⊓ K := congrArg Prod.fst he
      have h₂ : H ⊓ Kᶜ = J ⊓ Kᶜ := congrArg Prod.snd he
      have h₃ := congrArg₂ (· ⊔ ·) h₁ h₂
      simpa [← inf_sup_left] using h₃
  calc
    _ ≤ 2^r * connectingCount G + 2^r * B.ncard := Nat.add_le_add_left hprod _
    _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsum

def total (G : Graph n) : ℚ := 2^G.edgeSet.ncard
def conn (G : Graph n) : ℚ := connectingCount G
def spl (G : Graph n) (s t : Fin n) : ℚ := (splitSet G s t).ncard

lemma mass_bounds (G : Graph n) (s t : Fin n) :
    0 ≤ conn G ∧ 0 ≤ spl G s t ∧ conn G + spl G s t ≤ total G := by
  have h : connectingCount G + (splitSet G s t).ncard ≤ 2^G.edgeSet.ncard := by
    rw [add_comm, split_plus_connected, ← all_count]
    exact Set.ncard_le_ncard (fun _ hw => hw.1)
  unfold conn spl total
  exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by exact_mod_cast h⟩

lemma total_pos (G : Graph n) : 0 < total G := by unfold total; positivity

private lemma near_aux (C B N D : ℚ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hw : C + B ≤ N) (hd : 1 < D)
    (hcut : D * C + N ≤ D * N)
    (hq : (D-1)*((C+B)^2+C^2-2*N*C) ≤ C*B) :
    (D*B-N)^2 ≤ 2*D^2*N*(N-C-B) := by
  have he : 0 ≤ N-C-B := by linarith
  have hn : 0 ≤ N := by linarith
  by_cases h : N ≤ D*B
  · have hu : D * (B^2 - 2*C*(N-C-B)) ≤ N*B := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
      have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ D by linarith)
      have h₂ := mul_le_mul_of_nonneg_right hcut hb
      linarith
    have h₁ : (D*B-N)^2 ≤ D*B*(D*B-N) := by nlinarith
    have h₂ : D*B*(D*B-N) ≤ 2*D^2*C*(N-C-B) := by
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ D by linarith)]
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show C ≤ N by linarith) (by positivity)) he))
  · have h₁ : 0 ≤ N-D*B := by linarith
    have h₂ : N-D*B ≤ D*(N-C-B) := by linarith
    have h₃ : N-C-B ≤ 2*N := by linarith
    have h₄ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₃ he) (sq_nonneg D)
    have h₅ := mul_self_le_mul_self h₁ h₂
    linarith

theorem near_power (G : Graph n) (s t : Fin n) {r : ℕ} (hr : 0 < r)
    (h : MinCut G s t r) :
    ((2:ℚ)^r * spl G s t - total G)^2 ≤
      2 * ((2:ℚ)^r)^2 * total G * (total G - conn G - spl G s t) := by
  obtain ⟨hc,hb,hw⟩ := mass_bounds G s t
  apply near_aux _ _ _ _ hc hb hw (one_lt_pow₀ (by norm_num) hr.ne')
  · unfold conn total
    exact_mod_cast closed_cut G s t h
  · exact quadratic G s t h.1

theorem six_gap (G : Graph n) (s t : Fin n) (hh : IsHalfConnected G)
    (h : CutAtLeast G s t 6) : 125 * spl G s t < 46 * total G := by
  have hq : ((2:ℚ)^6-1) * ((conn G + spl G s t)^2 + (conn G)^2 -
      2 * total G * conn G) ≤ conn G * spl G s t := quadratic G s t h
  have he : 2 * conn G = total G := by
    unfold conn total
    unfold IsHalfConnected at hh
    exact_mod_cast hh
  have hn := total_pos G
  have hb := (mass_bounds G s t).2.1
  by_contra! hn'
  have h₁ := mul_le_mul_of_nonneg_right hn' hn.le
  have h₂ := mul_le_mul_of_nonneg_right hn' hb
  rw [← he] at hq hn hn' h₁ h₂
  nlinarith [sq_pos_of_pos (show 0 < conn G by linarith)]

#print axioms closed_cut
#print axioms near_power
#print axioms six_gap
end OMA.S_half_connected_spanning_subgraphs.CutFlower
