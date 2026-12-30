import CauchyPatch

/-!
A low strip can contribute at most a constant to the mean over a block
of the same length. No restriction on the phases is made here.
Compare the multiscale averaging argument of @joaotiagojose, note 3161971.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual

lemma near_prim (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) (k : ℕ)
    (sup : ∀ p ∈ S, 1 ≤ p.2 ∧ rad m p ≤ k) :
    ∑ p ∈ S, |prim m (d p) p| ≤ 1+5*(k:ℝ) := by
  induction k generalizing S with
  | zero =>
    have sub : S ⊆ {(m,(1:ℤ))} := by
      rintro ⟨x,y⟩ h
      have b := sup _ h
      simp only [rad] at b
      simp only [mem_singleton,Prod.mk.injEq]
      omega
    have c : S.card ≤ 1 := (card_le_card sub).trans (by simp)
    have a := sum_le_sum (s:=S) (fun p h => prim_small m (d p) p (sup p h).1)
    rw [sum_const,nsmul_eq_mul,mul_one] at a
    simpa only [Nat.cast_zero,mul_zero,add_zero] using
      a.trans (show (S.card:ℝ) ≤ 1 by exact_mod_cast c)
  | succ k ih =>
    let A := S.filter (fun p => rad m p = k+1)
    let B := S.filter (fun p => ¬rad m p = k+1)
    let f (p : Pt) := |prim m (d p) p|
    have s := shell_size (S:=A) (m:=m) (d:=k+1) (by omega) (fun p hp =>
      ⟨(sup p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    have bound : ∑ p ∈ A, f p ≤ 5 := by
      calc
        _ ≤ ∑ _p ∈ A, 1/((k+1:ℕ):ℝ) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨q,v⟩ := mem_filter.mp hp
          have t := prim_decay m (d p) p (sup _ q).1 (by omega)
          rwa [v] at t
        _ = (A.card:ℝ)*(1/((k+1:ℕ):ℝ)) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (5*((k+1:ℕ):ℝ))*(1/((k+1:ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast s) (by positivity)
        _ = _ := by field_simp
    have rest := ih B (by
      intro p hp
      obtain ⟨q,v⟩ := mem_filter.mp hp
      have u := sup p q
      exact ⟨u.1,by omega⟩)
    have eq : (∑ p ∈ A, f p)+(∑ p ∈ B, f p)=∑ p ∈ S, f p :=
      sum_filter_add_sum_filter_not _ _ _
    change ∑ p ∈ S, f p ≤ _
    change ∑ p ∈ B, f p ≤ _ at rest
    rw [← eq,Nat.cast_add,Nat.cast_one]
    linarith only [bound,rest]

lemma strip_size {m : ℤ} {H k : ℕ} {S : Finset Pt} (hk : H ≤ k)
    (s : ∀ p ∈ S, 1 ≤ p.2 ∧ p.2 ≤ H ∧ rad m p = k) : S.card ≤ 2*H := by
  have sub : S ⊆ ({m-(k:ℤ),m+k} ×ˢ Icc (1:ℤ) H) := by
    rintro ⟨x,y⟩ hp
    have t := s _ hp
    simp only [rad] at t
    simp only [mem_product,mem_insert,mem_singleton,mem_Icc]
    omega
  have z := card_le_card sub
  have two : (insert (m-(k:ℤ)) {m+k} : Finset ℤ).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  rw [card_product,Int.card_Icc,show ((H:ℤ)+1-1).toNat=H by omega] at z
  exact z.trans (Nat.mul_le_mul_right _ two)

lemma far_strip (m : ℤ) (f : Pt → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (S : Finset Pt) {H : ℕ} (hh : 1 ≤ H) (k : ℕ) (hk : H ≤ k)
    (h : ∀ p ∈ S, 1 ≤ p.2 ∧ p.2 ≤ H ∧ k ≤ rad m p ∧ |f p| ≤ C/(rad m p:ℝ)^2) :
    ∑ p ∈ S, |f p| ≤ 4*H*C/k := by
  classical
  induction S using Finset.strongInduction generalizing k with
  | H S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp,minimal⟩ := exists_min_image S (rad m) ne
      let j := rad m p
      have kj : k ≤ j := (h p hp).2.2.1
      have hj := hk.trans kj
      let A := S.filter fun q => rad m q = j
      let B := S.filter fun q => ¬rad m q = j
      have c := strip_size (m:=m) (S:=A) hj (by
        intro q hq
        obtain ⟨a,b⟩ := mem_filter.mp hq
        exact ⟨(h q a).1,(h q a).2.1,b⟩)
      have sub : B ⊂ S := by
        refine ⟨filter_subset _ _,fun back => ?_⟩
        exact (mem_filter.mp (back hp)).2 rfl
      have rest : ∑ q ∈ B, |f q| ≤ 4*H*C/((j+1:ℕ):ℝ) := by
        apply ih B sub (j+1) (by omega)
        intro q hq
        obtain ⟨a,b⟩ := mem_filter.mp hq
        have z : j ≤ rad m q := minimal q a
        exact ⟨(h q a).1,(h q a).2.1,by omega,(h q a).2.2.2⟩
      have hjR : (1:ℝ) ≤ j := by exact_mod_cast hh.trans hj
      have main : ∑ q ∈ A, |f q| ≤ 4*H*C/j - 4*H*C/((j:ℝ)+1) := by
        calc
          _ ≤ ∑ _q ∈ A, C/(j:ℝ)^2 := by
            apply sum_le_sum
            intro q hq
            obtain ⟨a,b⟩ := mem_filter.mp hq
            rw [← b]; exact (h q a).2.2.2
          _ = (A.card:ℝ)*(C/(j:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
          _ ≤ (2*(H:ℝ))*(C/(j:ℝ)^2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
          _ ≤ _ := by
            have hp : 0 < (j:ℝ) := by linarith
            field_simp
            linarith only [mul_nonneg hc (sub_nonneg.mpr hjR)]
      have split : (∑ q ∈ A, |f q|) + (∑ q ∈ B, |f q|) = ∑ q ∈ S, |f q| :=
        sum_filter_add_sum_filter_not _ _ _
      rw [Nat.cast_add,Nat.cast_one] at rest
      have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      exact le_trans (by linarith only [split,main,rest] : ∑ q ∈ S, |f q| ≤ 4*H*C/j)
        (div_le_div_of_nonneg_left (by positivity) pos (by exact_mod_cast kj))
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      positivity

lemma shift_rad (m j : ℤ) (p : Pt) : rad j p ≤ rad m p + (m-j).natAbs := by
  simp only [rad]
  omega

lemma strip_ends (m j : ℤ) (d : Pt → ℕ) (S : Finset Pt) {H : ℕ} (hh : 1 ≤ H)
    (span : (m-j).natAbs ≤ H) (sup : ∀ p ∈ S, 1 ≤ p.2 ∧ p.2 ≤ H) :
    ∑ p ∈ S, |prim m (d p) p - prim j (d p) p| ≤ 31*H := by
  let f (p : Pt) := prim m (d p) p - prim j (d p) p
  let A := S.filter (fun p => rad m p < 2*H)
  let B := S.filter (fun p => ¬rad m p < 2*H)
  have a := near_prim m d A (2*H) (by
    intro p h
    exact ⟨(sup _ (mem_filter.mp h).1).1,(mem_filter.mp h).2.le⟩)
  have b := near_prim j d A (3*H) (by
    intro p h
    obtain ⟨q,g⟩ := mem_filter.mp h
    exact ⟨(sup _ q).1,(shift_rad m j p).trans (by omega)⟩)
  have u : ∑ p ∈ A, |f p| ≤ (1+5*((2*H:ℕ):ℝ))+(1+5*((3*H:ℕ):ℝ)) := by
    have e := add_le_add a b
    rw [← sum_add_distrib] at e
    exact le_trans (sum_le_sum (fun p _ => abs_sub _ _)) e
  have v := far_strip m f (C:=2*H) (by positivity) B hh (2*H) (by omega) (by
    intro p h
    obtain ⟨q,g⟩ := mem_filter.mp h
    have z := sup _ q
    have e := shift_rad j m p
    have k : 2*H ≤ rad m p := by omega
    have l : rad m p ≤ 2*rad j p := by omega
    refine ⟨z.1,z.2,k,?_⟩
    have pos : 0 < (rad m p:ℝ) := by exact_mod_cast (show 0 < rad m p by omega)
    have pos' : 0 < (rad j p:ℝ) := by exact_mod_cast (show 0 < rad j p by omega)
    have y : |((m-j:ℤ):ℝ)| ≤ H := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast span
    refine (prim_diff m j (d p) p z.1 (by omega) (by omega)).trans ?_
    refine (div_le_div_of_nonneg_right y (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have t : (rad m p:ℝ) ≤ 2*rad j p := by exact_mod_cast l
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ (H:ℝ)*rad m p by positivity)])
  have eq : (∑ p ∈ A, |f p|)+(∑ p ∈ B, |f p|)=∑ p ∈ S, |f p| :=
    sum_filter_add_sum_filter_not _ _ _
  change ∑ p ∈ S, |f p| ≤ _
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hh
  have w : 4*(H:ℝ)*(2*H)/↑(2*H:ℕ) = 4*H := by push_cast;field_simp
  rw [w] at v
  push_cast at u
  linarith only [u,v,eq,hh']

end RotorMode
end
#print axioms RotorMode.near_prim
#print axioms RotorMode.far_strip
#print axioms RotorMode.strip_ends
