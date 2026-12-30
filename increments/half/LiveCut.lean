import LiveGap

/-! Every potential root in a small remaining core has a vertex with too
few common neighbors. Paths may use intermediate vertices anywhere. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset FairStates Tune
open scoped Classical
variable {d k n m : ℕ} {G F : SimpleGraph (Fin n)}
variable {u : Fin k ↪ Fin n} {v : Fin m ↪ Fin n}

lemma fall_apart (he : ∀ i j, ¬ G.Adj (u i) (u j))
    (hc : ∀ x, (∃ i, u i=x) ∨ (∃ j, v j=x)) (a : Fin m)
    (hs : stranded G u F) : ¬ Together v a F := by
  intro ht
  apply hs.2
  rw [connected_iff_exists_forall_reachable]
  refine ⟨v a,fun x => ?_⟩
  rcases hc x with ⟨i,rfl⟩|⟨j,rfl⟩
  · obtain ⟨w,hw,hw'⟩ := hs.1 i
    rcases hc w with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (he i j hw).elim
    exact (ht j).trans hw'.symm.reachable
  exact ht j

lemma pair_risk {x y : Fin n} {b : ℕ} (h : x≠y) (w : Fin b ↪ Fin n)
    (he : ∀ j, G.Adj x (w j) ∧ G.Adj y (w j)) :
    pr G (fun F => ¬F.Reachable x y) ≤ (3/4:ℝ)^b := by
  have hh := no_two_step univ w h w.injective (fun j _ => he j)
  rw [card_univ,Fintype.card_fin] at hh
  rw [← hh]
  exact pr_mono (fun _ _ hn _ _ e => hn (e.1.reachable.trans e.2.symm.reachable))

lemma error_floor (hm : m≤2^d) :
    4*(m*(3/4:ℝ)^(3*expense d))*(2*2^d:ℝ)^(2*depth d+2) ≤ 1 := by
  let D := 2+d+(d+1)*(2*depth d+2)
  have hle : D ≤ expense d := by unfold D expense;omega
  have ht : (3/4:ℝ)^(3*expense d) ≤ 1/2^D := by
    rw [pow_mul,← one_div_pow]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (3/4:ℝ)^3≤1/2) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
  have hs : (m:ℝ)≤2^d := by exact_mod_cast hm
  calc
    _ ≤ 4*((2:ℝ)^d*(1/2^D))*(2*2^d)^(2*depth d+2) := by gcongr
    _ = 1 := by
      rw [show (2:ℝ)*2^d=2^(d+1) by ring,← pow_mul]
      unfold D
      rw [pow_add,pow_add]
      field_simp
      ring

theorem sparse_pair (hg : IsHalfConnected G) (hd : 26≤d)
    (he : ∀ i j, ¬ G.Adj (u i) (u j)) (hu : ∀ i, G.degree (u i)=d)
    (hc : ∀ x, (∃ i, u i=x) ∨ (∃ j, v j=x)) (hm : m≤2^d) (a : Fin m) :
    ∃ j, a≠j ∧ ¬∃ w : Fin (3*expense d) ↪ Fin n,
      ∀ t, G.Adj (v a) (w t) ∧ G.Adj (v j) (w t) := by
  by_contra h
  have hb (j : Fin m) : pr G (fun F => ¬F.Reachable (v a) (v j)) ≤ (3/4:ℝ)^(3*expense d) := by
    by_cases ha : a=j
    · subst j
      have hz : pr G (fun F => ¬F.Reachable (v a) (v a))=0 := by simp
      rw [hz];positivity
    have hh : ∃ w : Fin (3*expense d) ↪ Fin n,
        ∀ t, G.Adj (v a) (w t) ∧ G.Adj (v j) (w t) :=
      Classical.byContradiction fun hn => h ⟨j,ha,hn⟩
    obtain ⟨w,hw⟩ := hh
    exact pair_risk (v.injective.ne ha) w hw
  have hp : pr G (stranded G u) ≤ m*(3/4:ℝ)^(3*expense d) := by
    refine le_trans ?_ ((union_bound G univ (fun j F => ¬F.Reachable (v a) (v j))).trans ?_)
    · apply pr_mono
      intro F _ hf
      have h' := fall_apart he hc a hf
      simpa only [Together,not_forall,mem_univ,true_and] using h'
    have hs := sum_le_sum (s:=univ) (fun i _ => hb i)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hs
  exact (live_gap hg hd he hu).not_ge (le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity))
    (error_floor hm))

#print axioms error_floor
#print axioms sparse_pair
end OMA.S_half_connected_spanning_subgraphs.PowerTable
