import RowOrder

/-! Tune the real interval once, then prescribe each possible even
residue without changing that interval, uniformly in the marker list. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dense
open SimpleGraph Finset Stars Tests Multi Tune Bags Colors FairStates
open scoped Classical
variable {n m k b j r s : ℕ} {y : ℝ}

noncomputable def yieldRate (T : Fans n r) := ∏ i, keep (T i).card

lemma rate_bounds (T : Fans n r) : 0 ≤ yieldRate T ∧ yieldRate T ≤ 1 :=
  ⟨prod_nonneg (fun _ _ => keep_ge _),prod_le_one (fun _ _ => keep_ge _) (fun _ _ => keep_le _)⟩

lemma together (a : Fin b) (hm : 16 ≤ m) (hb : 8*m ≤ b) (hb' : b ≤ 8*m*m)
    (hk : k+1 ≤ m) (hj : j ≤ m) (T : Fans (3*b) r)
    (U : Fans (3*b) k) (hu : Fixed U (8*m))
    (V : Fans (3*b) j) (hv : ∀ i, 8*m ≤ (V i).card) :
    let H := host (combined (k+1) (grid 3 b) (point a) T U V);
    yieldRate T - step m ≤ rel H ∧ rel H ≤ yieldRate T := by
  let W := stack (batch (k+1) (grid 3 b) (point a) U) V
  have hw (i) : 8*m ≤ (W i).card :=
    stack_floor (batch_degree a (fun j => (hu j).ge) hb _) hv i
  have h1 := near_product univ (fun i => (W i).card) (fun i _ => hw i)
  rw [card_univ,Fintype.card_fin] at h1
  have h2 := Multi.uniform (point a 0) (combined (k+1) (grid 3 b) (point a) T U V)
  dsimp only at h2 ⊢
  rw [split_off _ _ _ _ _ _ (fun S => keep S.card)] at h2
  have h3 := error_bound hm hb hb' hk hj
  obtain ⟨h4,h5⟩ := rate_bounds T
  refine ⟨le_trans ?_ h2.1,h2.2.trans (mul_le_of_le_one_right h4 h1.2)⟩
  have h6 := mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h1.2)
  unfold yieldRate W at *
  linarith only [h6,h1.1,h3]

lemma choose_tune (hs : 2 ≤ s) (hsm : s ≤ m) (hb : m ≤ b)
    (hy : 1/3 < y) (hy' : y ≤ 1) :
    ∃ (r : ℕ) (T : Fans (3*b) r), r ≤ 2*2^s+2*m ∧
      (∀ i, s ≤ (T i).card) ∧ (∀ i, Odd (W (grid 3 b) (T i))) ∧
      y ≤ yieldRate T ∧ yieldRate T < y + step m := by
  obtain ⟨r,d,hr,hd,hlo,hhi⟩ := tune hs hsm y hy hy'
  have sel (i : Fin r) : ∃ S : Finset (Fin (3*b)), S.card = d i.val ∧
      Odd (W (grid 3 b) S) := by
    obtain ⟨h1,h2⟩ := hd i.val i.isLt
    obtain ⟨S,hc,he⟩ := one_part (grid_wide 3 b) (h2.trans hb)
    have h0 : 2 ∣ (2:ℕ)^(d i.val) := dvd_pow_self _ (by omega)
    exact ⟨S,hc,Nat.odd_iff.mpr (by omega)⟩
  choose T ht ho using sel
  have he : yieldRate T=cum d r := by
    unfold yieldRate cum
    rw [← Fin.prod_univ_eq_prod_range (fun i => keep (d i)) r]
    exact prod_congr rfl (fun i _ => by rw [ht])
  exact ⟨r,T,hr,fun i => (hd _ i.isLt).1.trans_eq (ht i).symm,ho,he.symm ▸ hlo,he.symm ▸ hhi⟩

theorem select_data (a : Fin b) (hm : 16 ≤ m) (hb : 8*m ≤ b) (hb' : b ≤ 8*m*m)
    (hk : k+1 ≤ m) (hs : 2 ≤ s) (hsm : s ≤ m) (hy : 1/3 < y) (hy' : y ≤ 1) :
    ∃ (r : ℕ) (T : Fans (3*b) r), r ≤ 2*2^s+2*m ∧
      ∀ z : ℕ, ∃ U : Fans (3*b) k, Fixed U (8*m) ∧
      ∀ j, j ≤ m → ∀ V : Fans (3*b) j,
        (∀ i, 8*m ≤ (V i).card) → (∀ i, W (grid 3 b) (V i) ≡ 1 [MOD 2^(k+1)]) →
        let H := host (combined (k+1) (grid 3 b) (point a) T U V);
        s ≤ H.minDegree ∧ y-step m ≤ rel H ∧ rel H < y+step m ∧
        connectingCount H ≡ 2*z [MOD 2^(k+1)] ∧ ¬IsHalfConnected H := by
  obtain ⟨r,T,hr,ht,ho,hl,hu⟩ := choose_tune hs hsm (show m ≤ b by omega) hy hy'
  refine ⟨r,T,hr,?_⟩
  intro z
  have hkb : 2*(k+1) ≤ b := by omega
  obtain ⟨U,hU,hn,_,hz⟩ := regular_words (point a 0) (grid_wide 3 b) (point_right a)
    hkb hb (by omega) (by omega) T ho z
  refine ⟨U,hU,?_⟩
  intro j hj V hV hw
  obtain ⟨h1,h2⟩ := together a hm hb hb' hk hj T U hU V hV
  obtain ⟨h3,h4⟩ := preserve (point a 0) (grid_wide 3 b) (point_right a) hkb T ho U
    (fun i => by rw [hU];omega) hn V hw
  dsimp only
  refine ⟨Multi.min_degree (point a 0) _ (by omega) ?_,
    (sub_le_sub_right hl (step m)).trans h1,h2.trans_lt hu,h4.trans hz,h3⟩
  exact stack_floor (batch_degree a (stack_floor ht
    (fun i => by rw [hU];omega)) (by omega) _) (fun i => (show s≤8*m by omega).trans (hV i))

#print axioms together
#print axioms choose_tune
#print axioms select_data
end OMA.S_half_connected_spanning_subgraphs.Dense
