import BlockDegree

/-! A dyadic upper bound on the sum of isolation probabilities of all
classes of a partition, including the omitted root. -/
namespace OMA.S_half_connected_spanning_subgraphs.BlockFrontier
open SimpleGraph Finset Tune Frontier
open scoped Classical
variable {r n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin r}

lemma single (d : ℕ) : keep d * (1 + step d / 6)^6 ≤ 1 := by
  have hx := step_pos d
  have hu := step_le d
  have h := lower_pow (step d/6) (by positivity) (by linarith) 6
  norm_num only [Nat.cast_ofNat] at h
  have he : keep d ≤ (1-step d/6)^6 := by unfold keep;linarith
  refine (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ)≤(1+step d/6)^6)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith [sq_nonneg (step d)])

lemma plus_prod (f : Fin r → ℕ) (U : Finset (Fin r)) :
    1+(∑ i ∈ U, step (f i))/6 ≤ ∏ i ∈ U, (1+step (f i)/6) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have h0 := step_pos (f i)
    have h1 : 0 ≤ ∑ j∈U,step (f j) := sum_nonneg (fun _ _ => (step_pos _).le)
    linarith only [mul_nonneg h0.le h1,mul_le_mul_of_nonneg_left ih
      (show 0≤1+step (f i)/6 by positivity)]

lemma punctured_mass (f : Fin r → ℕ) (U : Finset (Fin r))
    (h : (1/2:ℝ) ≤ ∏ i ∈ U, keep (f i)) : (∑ i∈U,step (f i)) < 3/4 := by
  have he : (∏ i∈U, keep (f i))*(∏ i∈U, (1+step (f i)/6))^6≤1 := by
    rw [← prod_pow,← prod_mul_distrib]
    refine prod_le_one ?_ (fun i _ => single _)
    intro i _
    have := step_pos (f i)
    exact mul_nonneg (keep_ge _) (by positivity)
  by_contra! hh
  have h0 : 9/8 ≤ ∏ i∈U, (1+step (f i)/6) := by linarith only [hh,plus_prod f U]
  have h1 := (mul_le_mul h (pow_le_pow_left₀ (by norm_num) h0 6) (by positivity)
    (by linarith)).trans he
  norm_num at h1

lemma grid (f : Fin r → ℕ) (U : Finset (Fin r)) (d : ℕ) (h : ∀ i∈U, f i≤d) :
    (2:ℝ)^d*(∑ i∈U,step (f i))=((∑ i∈U,2^(d-f i):ℕ):ℝ) := by
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have he : (2:ℝ)^(d-f i)*2^f i=2^d := by rw [← pow_add,Nat.sub_add_cancel (h i hi)]
  rw [step,one_div_pow,← div_eq_mul_one_div,Nat.cast_pow,Nat.cast_ofNat]
  exact (div_eq_iff (by positivity)).mpr he.symm

lemma add_root (f : Fin r → ℕ) (U : Finset (Fin r)) (d : ℕ)
    (h : ∀ i∈U, f i≤d) (hd : 2≤d)
    (hh : (∑ i∈U,step (f i))<3/4) :
    (∑ i∈U,step (f i))+step d ≤ 3/4 := by
  have h1 := mul_lt_mul_of_pos_left hh (by positivity : 0<(2:ℝ)^d)
  have he : (2:ℝ)^d*(3/4)=3*2^(d-2) := by
    have hm : (2:ℝ)^(d-2)*2^2=2^d := by rw [← pow_add,Nat.sub_add_cancel hd]
    linarith
  rw [grid f U d h,he] at h1
  have h2 : (∑ i∈U,(2:ℕ)^(d-f i)) + 1 ≤ 3*2^(d-2) :=
    Nat.succ_le_of_lt (by exact_mod_cast h1)
  apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^d)
  rw [mul_add,grid f U d h,he,step,one_div_pow,← div_eq_mul_one_div,div_self (by positivity)]
  exact_mod_cast h2

lemma mass_from_products (hr : 3≤r) (f : Fin r → ℕ)
    (hprod : ∀ a, (1/2:ℝ) ≤ ∏ i ∈ univ.erase a,keep (f i)) :
    ∑ i, step (f i) ≤ 3/4 := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ f ⟨⟨0,by omega⟩,mem_univ _⟩
  let U := univ.erase a
  have hh := punctured_mass f U (hprod a)
  have hd : 2 ≤ f a := by
    by_contra! h
    have he (i : Fin r) (_ : i∈U) : 1/2 ≤ step (f i) := by
      have hi := ha i (mem_univ _)
      exact le_trans (by norm_num [step] : (1/2:ℝ) ≤ step 1) (step_mono (by omega))
    have hs := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,show U.card=r-1 by simp [U]] at hs
    have hp : (2:ℝ)≤(↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 2≤r-1 by omega)
    linarith
  rw [← sum_erase_add _ _ (mem_univ a)]
  exact add_root f U (f a) (fun i _ => ha i (mem_univ _)) hd hh

theorem total_mass (hr : 3≤r) (hg : IsHalfConnected G) (hc : Function.Surjective c) :
    ∑ i, step (deg G c i) ≤ 3/4 :=
  mass_from_products hr _ (partition_product hg hc)

theorem vertex_mass (hn : 3≤n) (hg : IsHalfConnected G) :
    ∑ i, step (G.degree i) ≤ 3/4 :=
  mass_from_products hn _ (half_product hg)

#print axioms vertex_mass
#print axioms punctured_mass
#print axioms total_mass
end OMA.S_half_connected_spanning_subgraphs.BlockFrontier
