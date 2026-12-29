import Length
import OneExtra
import CombineLayers

/-!
At most two occurrences of each positive label, with unrestricted zeros.
Liuning Peng with OpenAI Codex. The single layer step uses @dataventurex's
proved OMA R3.H3 via the construction in OneExtra.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks
variable {K c n m : ℕ}

def remainder (c : ℕ) (ls : List ℕ) : ℕ :=
  (ls.map fun l => tri l % c).sum

lemma extract_layers (c : ℕ) (ls : List ℕ) (small : ∀ l ∈ ls, 2*l < c) :
    ∃ R X : Bag, rows ls = R+X ∧ R.sum = remainder c ls ∧
      (R.sum = 0 → R = 0) ∧ Pack c X := by
  induction ls with
  | nil => exact ⟨0,0,by simp [rows],by simp [remainder],fun _ => rfl,Pack.empty⟩
  | cons l ls ih =>
    obtain ⟨R,X,e,s,z,px⟩ := ih (fun j hj => small j (List.mem_cons_of_mem _ hj))
    obtain ⟨A,Y,w,za,py,ey⟩ := one_extra l c (tri l / c) (tri l % c) (small l (by simp))
      (Nat.div_add_mod (tri l) c).symm
    refine ⟨A+R,Y+X,?_,?_,?_,py.add px⟩
    · rw [rows,e,ey]; ac_rfl
    · simp [Multiset.sum_add,w,s,remainder]
    · rw [Multiset.sum_add]
      intro h
      rw [za (by omega),z (by omega),zero_add]

theorem combine_remainders {ls : List ℕ} (small : ∀ l ∈ ls, 2*l < c)
    (div : c ∣ (rows ls).sum) (bound : remainder c ls < 2*c) : Pack c (rows ls) := by
  obtain ⟨R,X,e,s,z,px⟩ := extract_layers c ls small
  rw [e,Multiset.sum_add] at div
  rw [e]
  apply Pack.add _ px
  obtain ⟨k,hk⟩ := (Nat.dvd_add_iff_left px.divides).mpr div
  have le : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left c h
    omega
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · rw [z (by omega)]; exact .empty
  · exact Pack.single (by omega)

lemma count_layers (ls : List ℕ) (p : ∀ l ∈ ls, 1 ≤ l) :
    (rows ls).count 1 = ls.length := by
  induction ls with
  | nil => simp [rows]
  | cons l ls ih =>
    have h := p l (by simp)
    have one : (row l).count 1 = 1 := by
      have nd := row_clean l
      have le := Multiset.nodup_iff_count_le_one.mp nd 1
      have pos := Multiset.count_pos.mpr (row_mem.mpr (show 1 ≤ 1 ∧ 1 ≤ l from ⟨le_rfl,h⟩))
      omega
    rw [rows,Multiset.count_add,one,ih (fun i hi => p i (List.mem_cons_of_mem _ hi))]
    simp [add_comm]

lemma two_rows {k : ℕ} (small : 2*k < c) (y : ℕ → ℕ) (hy : Down k y)
    (thin : (band k y).count 1 ≤ 2) (dv : c ∣ (band k y).sum) : Pack c (band k y) := by
  obtain ⟨ls,e,_,h⟩ := layers k y hy
  rw [← e] at dv thin ⊢
  rw [count_layers ls (fun j hj => (h j hj).1)] at thin
  apply combine_remainders (fun j hj => by have := h j hj; omega) dv
  have lt (i) : tri i % c < c := Nat.mod_lt _ (by omega)
  match ls with
  | [] => simp [remainder]; omega
  | [l] => simp [remainder]; have := lt l; omega
  | [l,j] => simp [remainder]; have := lt l; have := lt j; omega
  | _::_::_::_ => simp at thin

lemma thinner {k : ℕ} (y : ℕ → ℕ) (hy : Down c y) (hk : 2*k < c)
    (thin : (band c y).count 1 ≤ 2) :
    ∃ (z : ℕ → ℕ) (B : Bag), Down k z ∧ (band k z).count 1 ≤ 2 ∧ Pack c B ∧
      band c y = band k z + (∑ i ∈ range (c-1-k-k),
        Multiset.replicate (y (k+i+1)) (k+i+1)) + B := by
  obtain ⟨z,B,hz,hB,e⟩ := paired y hy hk
  rw [e,Multiset.count_add,Multiset.count_add] at thin
  exact ⟨z,B,hz,by omega,hB,e⟩

theorem positive_thin (c : ℕ) (pos : 0 < c) (k : ℕ) (kc : k ≤ c) (y : ℕ → ℕ)
    (hy : Down k y) (thin : (band k y).count 1 ≤ 2)
    (dv : c ∣ (band k y).sum) : Pack c (band k y) := by
  induction c using Nat.strong_induction_on generalizing k y with
  | h c ih =>
    obtain ⟨w,h,e⟩ := truncate y kc
    rw [← e] at thin dv ⊢
    have hw := h hy
    rcases show c = 2*(c/2)+1 ∨ c = c/2+c/2 by omega with odd|even
    · obtain ⟨z,B,hz,cap,hB,eq⟩ := thinner w hw (k:=c/2) (by omega) thin
      rw [show c-1-c/2-c/2 = 0 by omega,range_zero,sum_empty,add_zero] at eq
      rw [eq] at dv ⊢
      rw [Multiset.sum_add] at dv
      exact (two_rows (by omega) z hz cap ((Nat.dvd_add_iff_left hB.divides).mpr dv)).add hB
    · let d := c/2
      have de : c = d+d := even
      have pd : 0 < d := by omega
      obtain ⟨z,B,hz,cap,hB,eq⟩ := thinner w hw (k:=d-1) (by omega) thin
      rw [show c-1-(d-1)-(d-1) = 1 by omega,sum_range_one,Nat.add_zero,
        Nat.sub_add_cancel pd] at eq
      rw [eq] at dv ⊢
      rw [Multiset.sum_add] at dv
      have all := (Nat.dvd_add_iff_left hB.divides).mpr dv
      have mid : Pack d (Multiset.replicate (w d) d) := by
        simpa only [Multiset.nsmul_singleton] using
          (Pack.single (X:=({d} : Bag)) (c:=d) (by simp)).copies (w d)
      have hd : d ∣ c := by rw [de]; exact dvd_add (dvd_refl d) (dvd_refl d)
      have half := dvd_trans hd all
      rw [Multiset.sum_add] at half
      have fine := ih d (by omega) pd _ (by omega : d-1 ≤ d) z hz cap
        ((Nat.dvd_add_iff_left mid.divides).mpr half)
      rw [de] at all
      have both := (fine.add mid).fold pd all
      rw [← de] at both
      exact both.add hB

theorem two_copies (hK : 1 ≤ K) (hk : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ i, 1 ≤ i → i < K → y (i+1) ≤ y i) (thin : y 1 ≤ 2)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (room : 4*c+1 < (n+2)^2) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have pack := positive_thin c (by omega) K hk y down (by rwa [band_ones hK])
    ⟨m,(weight_total K y).trans wt⟩
  let h := (n+2)/2
  have p : 1 ≤ h := by unfold h; omega
  have e := quadratic (K:=K) (y:=y) h (fun i pi ik => (down 1 i le_rfl pi ik).trans thin)
  apply pad_by_stock pack (by omega) mass wt h
  rcases show n+2=2*h ∨ n+2=2*h+1 by unfold h; omega with eq|eq
  · nlinarith [show h-1+1 = h by omega]
  · nlinarith [show h-1+1 = h by omega]
end PositiveBlocks
