import ExtensionBands

/-! Two different labelled separating cuts cannot both be small in a
half-to-half extension. We count edge sets after suppressing a blocker.
The separating cut labelled S always means s in S, t outside S. -/
noncomputable section
open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {G H : Graph n} {s t : Fin n} {S T : Set (Fin n)}

private lemma walk_side (H : Graph n) (S : Set (Fin n))
    (h : ∀ i j, H.Adj i j → (i ∈ S ↔ j ∈ S)) (i j : Fin n)
    (hw : H.Reachable i j) : i ∈ S ↔ j ∈ S := by
  obtain ⟨w⟩ := hw
  induction w with
  | nil => exact Iff.rfl
  | cons he _ ih => exact (h _ _ he).trans ih

private lemma within (hm : H ≤ G) (hl : H ≤ (crossing G S)ᶜ)
    (i j : Fin n) (e : H.Adj i j) : i ∈ S ↔ j ∈ S := by
  by_contra h
  exact (hl e).2 ⟨hm e,h⟩

private lemma pinned (hs : s ∈ S) (ht : t ∉ S) (hm : H ≤ G)
    (hl : H ≤ (crossing G S)ᶜ) (hw : touches H s t) : side s H = S := by
  ext v
  constructor
  · exact fun hv => (walk_side H S (within hm hl) s v hv).mp hs
  · intro hv
    exact (hw v).elim id (fun h => (ht ((walk_side H S (within hm hl) t v h).mpr hv)).elim)

def failure (G : Graph n) (s t : Fin n) := total G - conn G - spl G s t
def size (G : Graph n) (S : Set (Fin n)) := (crossing G S).edgeSet.ncard

private theorem suppress (G D : Graph n) (s t : Fin n)
    (h : ∀ H : Graph n, H ≤ G → H ≤ Dᶜ → ¬touches H s t) :
    total G ≤ (2:ℚ)^D.edgeSet.ncard * failure G s t := by
  let L := G ⊓ Dᶜ
  let U := {H : Graph n | H ≤ G}
  let M := {H : Graph n | H ≤ L}
  let B := {H : Graph n | H ≤ D}
  have hi : U.ncard ≤ B.ncard * M.ncard := by
    rw [← Set.ncard_prod]
    apply Set.ncard_le_ncard_of_injOn (fun H => (H ⊓ D,H ⊓ Dᶜ))
    · intro H hH
      exact ⟨show H ⊓ D ≤ D from inf_le_right, show H ⊓ Dᶜ ≤ L from
        inf_le_inf (show H ≤ G from hH) le_rfl⟩
    · intro H _ J _ e
      have h₁ : H ⊓ D = J ⊓ D := congrArg Prod.fst e
      have h₂ : H ⊓ Dᶜ = J ⊓ Dᶜ := congrArg Prod.snd e
      simpa [← inf_sup_left] using congrArg₂ (· ⊔ ·) h₁ h₂
  have hj : M.ncard + (wired G s t).ncard ≤ U.ncard := by
    have hd : Disjoint M (wired G s t) := by
      rw [Set.disjoint_left]
      intro H hH hw
      exact h H hw.1 (le_trans (show H ≤ G ⊓ Dᶜ from hH) inf_le_right) hw.2
    rw [← Set.ncard_union_eq hd]
    exact Set.ncard_le_ncard (fun _ he =>
      he.elim (fun hH => le_trans (show _ ≤ G ⊓ Dᶜ from hH) inf_le_left) (fun hw => hw.1))
  have he : U.ncard = 2^G.edgeSet.ncard := all_count _
  rw [he,show B.ncard = 2^D.edgeSet.ncard from all_count _] at hi
  rw [he, ← split_plus_connected] at hj
  have hq : (M.ncard:ℚ) + (spl G s t + conn G) ≤ total G := by
    unfold spl conn total
    exact_mod_cast hj
  have hq' : total G ≤ (2:ℚ)^D.edgeSet.ncard * (M.ncard:ℚ) := by
    unfold total
    exact_mod_cast hi
  exact hq'.trans (mul_le_mul_of_nonneg_left (by unfold failure; linarith) (by positivity))

theorem internal_cut (G : Graph n) (s t : Fin n) (S : Set (Fin n))
    (hne : S.Nonempty) (hs : s ∉ S) (ht : t ∉ S) :
    total G ≤ (2:ℚ)^(size G S) * failure G s t := by
  apply suppress G (crossing G S) s t
  intro H hm hl hw
  obtain ⟨v,hv⟩ := hne
  exact (hw v).elim (fun e => hs ((walk_side H S (within hm hl) s v e).mpr hv))
    (fun e => ht ((walk_side H S (within hm hl) t v e).mpr hv))

theorem double_cut (G : Graph n) (s t : Fin n)
    (hs : s ∈ S) (ht : t ∉ S) (hs' : s ∈ T) (ht' : t ∉ T) (hne : S ≠ T) :
    total G ≤ (2:ℚ)^(size G S + size G T) * failure G s t := by
  let D := crossing G S ⊔ crossing G T
  have h : total G ≤ (2:ℚ)^D.edgeSet.ncard * failure G s t := by
    apply suppress
    intro H hm hl hw
    have h₁ : H ≤ (crossing G S)ᶜ := fun _ _ e =>
      ⟨e.ne,fun he => (hl e).2 (Or.inl he)⟩
    have h₂ : H ≤ (crossing G T)ᶜ := fun _ _ e =>
      ⟨e.ne,fun he => (hl e).2 (Or.inr he)⟩
    exact hne ((pinned hs ht hm h₁ hw).symm.trans (pinned hs' ht' hm h₂ hw))
  have hd : D.edgeSet.ncard ≤ size G S + size G T := by
    have sub : D.edgeSet ⊆ (crossing G S).edgeSet ∪ (crossing G T).edgeSet := by
      intro e
      refine Sym2.inductionOn e ?_
      intro i j
      exact fun he => he
    exact (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have hp := (mass_bounds G s t).2.2
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd)
    (by unfold failure; linarith))

variable {k l : ℕ} {f : Fin k ↪ Fin n} {j : Fin l ↪ Fin n}
variable {a b : Fin k} {u v : Fin l} {A : Graph k} {K : Graph l}

/-- At most one small cut separates the terminals. -/
theorem unique_small (F : Frame f j a b u v) (hd : Disjoint (A.map f) (K.map j))
    (hA : IsHalfConnected A) (hG : IsHalfConnected (A.map f ⊔ K.map j))
    {P Q : Set (Fin l)} (hp : u ∈ P) (hp' : v ∉ P) (hq : u ∈ Q) (hq' : v ∉ Q)
    (hl : (2:ℚ)^(size K P + size K Q + 1) * beta A a b < 1) : P = Q := by
  by_contra hn
  have he : total A * failure K u v = 2 * spl A a b * conn K := by
    have h : total A * (spl K u v + conn K) + 2 * spl A a b * conn K =
        total A * total K := by
      unfold total spl conn
      exact_mod_cast extension_counts F hd hA hG
    unfold failure
    linarith
  have ht := total_pos A
  have hk := total_pos K
  have H := mul_le_mul_of_nonneg_left (double_cut K u v hp hp' hq hq' hn) ht.le
  rw [mul_left_comm,he] at H
  rw [beta, ← mul_div_assoc,div_lt_iff₀ ht,one_mul,pow_succ] at hl
  have hc : conn K ≤ total K := by linarith [(mass_bounds K u v).2.1,(mass_bounds K u v).2.2]
  have ht' := mul_le_mul_of_nonneg_left hc (show
    0 ≤ (2:ℚ)^(size K P + size K Q) * 2 * spl A a b by
      have := (mass_bounds A a b).2.1
      positivity)
  linarith only [ht',H,mul_lt_mul_of_pos_right hl hk]

#print axioms internal_cut
#print axioms double_cut
#print axioms unique_small
end OMA.S_half_connected_spanning_subgraphs.CutFlower
