import LocalRepair

/-! Remember the original choices on a small separator and two spokes.
This recovers the input state and bounds the probability of the edits. -/
namespace OMA.S_half_connected_spanning_subgraphs.Local
open SimpleGraph Finset Cuts Retain Dom Join FairStates
open scoped Classical
variable {n : ℕ} {I : Finset (Fin n)} {G F H D : SimpleGraph (Fin n)}
variable {v x y : Fin n}

lemma determine (h : F ≤ H ⊔ D) (he : F ⊓ D=H ⊓ D) : F ≤ H := by
  have ht := inf_eq_left.mpr h
  rw [inf_sup_left,he] at ht
  exact ht.ge.trans (sup_le inf_le_right inf_le_left)

lemma replace {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ F ≤ G, P F → ∃ H ≤ G, Q H ∧ F ≤ H ⊔ D ∧ H ≤ F ⊔ D) :
    ways G P ≤ ways G Q * 2^D.edgeSet.ncard := by
  let A := {F : SimpleGraph (Fin n) // F ≤ G ∧ P F}
  let B := {F : SimpleGraph (Fin n) // F ≤ G ∧ Q F}
  let C := {F : SimpleGraph (Fin n) // F ≤ D}
  choose f hf hq hm hn using fun z : A => h z.val z.property.1 z.property.2
  let g : A → B × C := fun z => (⟨f z,hf z,hq z⟩,⟨z.val ⊓ D,inf_le_right⟩)
  have hi : Function.Injective g := by
    have sub (z w : A) (e : g z=g w) : z.val ≤ w.val := by
      have he : f z = f w := congrArg (fun p : B × C => p.1.val) e
      have hu : z.val ⊓ D=w.val ⊓ D := congrArg (fun p : B × C => p.2.val) e
      apply determine _ hu
      have hh := hm z
      rw [he] at hh
      exact hh.trans (sup_le (hn w) le_sup_right)
    exact fun z w e => Subtype.ext (le_antisymm (sub _ _ e) (sub _ _ e.symm))
  unfold ways
  rw [← all_count,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq {F | F ≤ G ∧ Q F},
      ← Nat.card_coe_set_eq {F | F ≤ D},← Nat.card_prod]
  exact Nat.card_le_card_of_injective g hi

lemma edge_bound (D : SimpleGraph (Fin n)) (x y : Fin n) :
    (D ⊔ link x y).edgeSet.ncard ≤ D.edgeSet.ncard+1 := by
  have ht : (link x y).edgeSet ⊆ {s(x,y)} := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro h
      have hm : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := ((mem_edgeSet _).mp h).2
      change s(i,j)=s(x,y)
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact Sym2.eq_swap
  rw [edgeSet_sup]
  have he := Set.ncard_le_ncard ht
  rw [Set.ncard_singleton] at he
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left he _)

theorem separator_cost (hs : Separating G I x y D)
    (hv : v∈I) (hx : x∉I) (hy : y∉I) (ex : G.Adj v x) (ey : G.Adj v y) :
    pr G (fun F => Joined F I) ≤ pr G (changes I)*2^(D.edgeSet.ncard+2) := by
  let E := D ⊔ link v x ⊔ link v y
  have he : E.edgeSet.ncard ≤ D.edgeSet.ncard+2 :=
    (edge_bound _ v y).trans (Nat.succ_le_succ (edge_bound _ v x))
  have hh : ways G (fun F => Joined F I) ≤ ways G (changes I)*2^E.edgeSet.ncard :=
    replace (fun F hf hc => edit hf hs hc hv hx hy ex ey)
  have hn := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he))
  unfold pr
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)

theorem resistant (hg : IsHalfConnected G) (hi : Stable G I) {t : ℕ}
    (hp : pr G (changes I) < 1/(2:ℝ)^(t+4))
    (hv : v∈I) (ex : G.Adj v x) (ey : G.Adj v y) (D : SimpleGraph (Fin n))
    (hd : D.edgeSet.ncard ≤ t) : (rest (G \ D) I).Reachable x y := by
  by_contra hs
  have h1 := separator_cost (D:=D) (x:=x) (y:=y) hs hv
    (Retain.avoid hi hv ex) (Retain.avoid hi hv ey) ex ey
  have h2 : (2:ℝ)^(D.edgeSet.ncard+2) ≤ 2^(t+2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 := (mul_lt_mul_of_pos_right hp (by positivity : (0:ℝ)<2^(t+2)))
  have hh : 1/(2:ℝ)^(t+4)*2^(t+2)=1/4 := by
    rw [show t+4=t+2+2 by omega,pow_add (2:ℝ) (t+2) 2]
    field_simp
    ring
  rw [hh] at h3
  have hlo : 1/2 - pr G (fun F => Joined F I) ≤ pr G (changes I) := by
    have hw := all_subsets hg (Subset.refl I)
    linarith only [(abs_le.mp hw).1]
  have hu : pr G (changes I) ≤ 1/4 := by
    have hab := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^2)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 2 ≤ t+4 by omega))
    exact hp.le.trans (hab.trans (by norm_num))
  linarith only [h1,h3,hlo,hu,mul_le_mul_of_nonneg_left h2 (nonneg G (changes I))]

#print axioms replace
#print axioms separator_cost
#print axioms resistant
end OMA.S_half_connected_spanning_subgraphs.Local
