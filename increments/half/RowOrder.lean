import DenseLoss

/-! Add an arbitrary list of marker vertices after building the
tripartite example. They are independent of the other new vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dense
open SimpleGraph Finset Stars Tests Multi Tune Bags Colors
open scoped Classical
variable {n m k b j r K : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

noncomputable def combined (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (T : Fans n r) (U : Fans n k) (V : Fans n j) :=
  stack (batch K c f (stack T U)) V

theorem reorder {R : Type} [CommMonoid R] (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (T : Fans n r) (U : Fans n k) (V : Fans n j) (w : Finset (Fin n) → R) :
    (∏ i, w (combined K c f T U V i)) =
      ∏ i, w (batch K c f (stack (stack T V) U) i) := by
  unfold combined
  rw [stack_prod,batch_prod,batch_prod,stack_prod,stack_prod,stack_prod]
  ac_rfl

theorem split_off {R : Type} [CommMonoid R] (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (T : Fans n r) (U : Fans n k) (V : Fans n j) (w : Finset (Fin n) → R) :
    (∏ i, w (combined K c f T U V i)) =
      (∏ i, w (T i)) * ∏ i, w (stack (batch K c f U) V i) := by
  unfold combined
  rw [stack_prod,stack_prod,batch_prod,batch_prod,stack_prod]
  ac_rfl

theorem exact_reorder (o : Fin n) (K : ℕ) (c : Fin n → Fin 3) (f : Fin 3 → Fin n)
    (T : Fans n r) (U : Fans n k) (V : Fans n j) :
    connectingCount (Stars.attach (graph c) (combined K c f T U V)) =
       connectingCount (assembled K c f (stack T V) U) ∧
    (Stars.attach (graph c) (combined K c f T U V)).edgeSet.ncard =
       (assembled K c f (stack T V) U).edgeSet.ncard := by
  unfold assembled
  constructor
  · have h : (connectingCount (Stars.attach (graph c) (combined K c f T U V)):ℤ) =
       connectingCount (Stars.attach (graph c) (batch K c f (stack (stack T V) U))) := by
      rw [formula o,formula o]
      apply sum_congr rfl
      intro p _
      unfold term
      rw [reorder K c f T U V (fun S => (weight p S:ℤ))]
    exact_mod_cast h
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  dsimp only
  rw [total,total,reorder K c f T U V (fun S => (2:ℕ)^S.card)]

theorem unit_marker (h : Wide c b) (hm : 16≤m) (hb : 8*m≤b) (hk : k+1≤m) :
    ∃ S : Finset (Fin n), S.card=8*m ∧ W c S ≡ 1 [MOD 2^(k+1)] := by
  obtain ⟨S,hs,hw⟩ := three_load h 1 1 (8*m-2) (by omega) (by omega) (by omega)
  rw [pow_one] at hw
  refine ⟨S,by omega,?_⟩
  rw [show W c S=1+2^(8*m-2) by omega,Nat.add_modEq_left_iff]
  exact Nat.pow_dvd_pow 2 (by omega)

lemma units (V : Fans n j) (hv : ∀ i, W c (V i) ≡ 1 [MOD 2^(k+1)]) :
    (∀ i, Odd (W c (V i))) ∧ mass c V ≡ 1 [MOD 2^(k+1)] := by
  constructor
  · intro i
    have h := (hv i).of_dvd (dvd_pow_self (2:ℕ) (Nat.succ_ne_zero k))
    rw [Nat.odd_iff]
    exact h
  have h (S : Finset (Fin j)) : (∏ i ∈ S, W c (V i)) ≡ 1 [MOD 2^(k+1)] := by
    induction S using Finset.induction_on with
    | empty => rw [prod_empty]
    | @insert i S hi ih =>
      rw [prod_insert hi]
      simpa only [one_mul] using (hv i).mul ih
  exact h univ

theorem preserve (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2*(k+1) ≤ b) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) (hn : ∀ i, ¬Exceptional c (U i))
    (V : Fans n j) (hv : ∀ i, W c (V i) ≡ 1 [MOD 2^(k+1)]) :
    let H := Stars.attach (graph c) (combined (k+1) c f T U V)
    ¬IsHalfConnected H ∧
      connectingCount H ≡ connectingCount (assembled (k+1) c f T U) [MOD 2^(k+1)] := by
  obtain ⟨h1,h2⟩ := units V hv
  have ht' : ∀ i, Odd (W c (stack T V i)) := by
    intro i
    unfold stack
    cases finSumFinEquiv.symm i with
    | inl a => exact ht a
    | inr a => exact h1 a
  obtain ⟨hc,he⟩ := exact_reorder o (k+1) c f T U V
  dsimp only
  constructor
  · unfold IsHalfConnected
    rw [hc,he]
    intro hm
    obtain ⟨i,hi⟩ := need_exception o h hf hb (by omega) (stack T V) ht' U hu hm
    exact hn i hi
  rw [hc]
  apply (three o h hf hb (stack (stack T V) U)).trans
  apply Nat.ModEq.trans _ (three o h hf hb (stack T U)).symm
  rw [stack_prod (stack T V) U (weight (Setoid.ker c)),stack_prod T V (weight (Setoid.ker c)),
    stack_prod T U (weight (Setoid.ker c))]
  apply Nat.ModEq.mul_left 2
  apply Nat.ModEq.mul_left
  apply Nat.ModEq.mul_right
  simpa only [mass,W,mul_one] using h2.mul_left (mass c T)

#print axioms exact_reorder
#print axioms unit_marker
#print axioms preserve
end OMA.S_half_connected_spanning_subgraphs.Dense
