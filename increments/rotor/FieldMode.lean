import FiniteGrid
import ArrayMode

/-!
An angular estimate in the linear variables. The east bit moves one
column, so summation by parts costs a uniformly summable error. The
quadratic-denominator test involves only the two bounded auxiliary fields.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorGrid
open Finset RotorDual Compass RotorMode OMA.S_oeis_a402155
open RotorCycles (Balanced ZTable)

def vc (m : ℤ) (p : Pt) := vert ((p.1-m:ℤ):ℝ) ((p.2-1:ℤ):ℝ)
def hc (m : ℤ) (p : Pt) := horiz ((p.1-m:ℤ):ℝ) ((p.2-1:ℤ):ℝ)
def vectorTerm (d t : ZTable) (m : ℤ) (p : Pt) :=
  (d p:ℝ) * vc m p + (t p:ℝ) * hc m p
def vectorMode (d t : ZTable) (m : ℤ) := ∑ᶠ p : Pt, vectorTerm d t m p

lemma raw_angular (z : ZTable) (m : ℤ) (p : Pt) :
    angular m (digits z p) p =
      (D z p:ℝ)*vc m p + ((A z p:ℝ) + (B z p:ℝ))*hc m p := by
  have a : tag 1 (digits z p) - tag 3 (digits z p) = (D z p:ℝ) := by
    unfold tag digits D N
    split_ifs <;> norm_num <;> norm_cast <;> omega
  have b : tag 2 (digits z p) = (A z p:ℝ) + (B z p:ℝ) := by
    unfold tag digits A B N
    split <;> norm_cast <;> omega
  simp only [angular,a,b,vc,hc]

def bit3 (z : ZTable) (p : Pt) : ℕ := if B z p=1 then 3 else 0

lemma west_angular (z : ZTable) (m : ℤ) (p : Pt) :
    angular m (bit3 z p) p = (B z p:ℝ)*hc m p := by
  have h := bits z p
  by_cases e : B z p = 1
  · norm_num [bit3,e,angular,tag,hc]
  · have a : B z p = 0 := by omega
    norm_num [bit3,a,angular,tag]

variable {n : ℕ} {v d t z : ZTable} {S : Finset Pt}

lemma sum_angular (hs : covers z S) (m : ℤ) :
    staticMode (digits z) m = ∑ p ∈ S, angular m (digits z p) p := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  by_contra no
  have u : z p = 0 := by by_contra ne;exact no (hs.2 _ ne).1
  apply hp
  change angular m (digits z p) p = 0
  rw [show digits z p = 0 by simp [digits,u]]
  exact (empty_phase m p).1

lemma sum_vector (hs : covers z S) (m : ℤ) :
    vectorMode (D z) (T z) m = ∑ p ∈ S, vectorTerm (D z) (T z) m p := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  by_contra no
  have a : z p = 0 := by by_contra ne; exact no (hs.2 _ ne).1
  have b : z (right p) = 0 := by
    by_contra ne
    have h := (hs.2 _ ne).2 west
    apply no
    simpa [right,vect,Prod.mk_add_mk] using h
  apply hp
  norm_num [vectorTerm,T,D,A,B,N,a,b]

lemma reassign (hz : Balanced n z) (m : ℤ) :
    |vectorMode (D z) (T z) m - staticMode (digits z) m| ≤ 5293 := by
  obtain ⟨S,hs⟩ := covering hz
  have move := translation S (vect west) (fun p => (B z p:ℝ)) (hc m) (by
    intro p h
    have ne : z p ≠ 0 := by intro a; norm_num [B,N,a] at h
    exact ⟨(hs.2 _ ne).1,(hs.2 _ ne).2 west⟩)
  have bwd (p : Pt) : p - vect west = right p := by
    rcases p with ⟨x,y⟩
    simp [right,vect,Prod.mk_sub_mk]
  have shift (p : Pt) : hc m (p+vect west) = hc (m+1) p := by
    simp only [hc,vect,Prod.fst_add,Prod.snd_add,add_zero]
    rw [show p.1 + -1 - m = p.1-(m+1) by omega]
  simp only [bwd,shift] at move
  let R := S.filter (fun p => 1 ≤ p.2)
  let f (p : Pt) := angular m (bit3 z p) p - angular (m+1) (bit3 z p) p
  have a : ∑ p ∈ R, f p = ∑ p ∈ S, f p := by
    apply sum_subset (filter_subset _ _)
    intro p hp no
    have u : p.2 ≤ 0 := by
      by_contra! hg
      exact no (mem_filter.mpr ⟨hp,show 1 ≤ p.2 by omega⟩)
    simp only [f,west_angular]
    norm_num [B,N,hz.2.1 _ u]
  have b := adjacent_sum (m+1) (bit3 z) R (fun _ hp => (mem_filter.mp hp).2)
  rw [add_sub_cancel_right] at b
  have c : |∑ p ∈ R, f p| ≤ 5293 := (abs_sum_le_sum_abs _ _).trans b
  rw [a] at c
  have eq : vectorMode (D z) (T z) m - staticMode (digits z) m = -∑ p ∈ S, f p := by
    rw [sum_vector hs,sum_angular hs]
    simp only [f,vectorTerm,raw_angular,west_angular,T,Int.cast_add,add_mul,sum_add_distrib,
      sum_sub_distrib,move]
    ring
  rw [eq,abs_neg];exact c

theorem grid_error (h : Feasible n v d t) (m : ℤ) :
    |(c n m:ℝ) - n*q m + vectorMode d t m| ≤ 12505714 := by
  have z := unpacked h
  have a := certificate_error z m
  have b := reassign z m
  obtain ⟨_,i,j⟩ := right_inverse h.1
  rw [i,j] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a,b]

theorem grid_pair (h : Feasible n v d t) :
    |((2*(bottom v d 0+bottom v d 1)-(n:ℤ):ℤ):ℝ) + 4*vectorMode d t 0| ≤ 50054614 := by
  have z := unpacked h
  have a := certificate_error z 0
  have b := certificate_error z 1
  have u := reassign z 0
  obtain ⟨_,i,j⟩ := right_inverse h.1
  rw [i,j] at u
  have adj : |staticMode (digits (recover v d t)) 0 - staticMode (digits (recover v d t)) 1| ≤ 5293 := by
    obtain ⟨S,hs⟩ := covering z
    rw [sum_angular hs,sum_angular hs,← sum_sub_distrib]
    let f (p : Pt) := angular 0 (digits (recover v d t) p) p - angular 1 (digits (recover v d t) p) p
    let R := S.filter (fun p => 1 ≤ p.2)
    have e : ∑ p ∈ R, f p = ∑ p ∈ S, f p := by
      apply sum_subset (filter_subset _ _)
      intro p hp no
      have a : p.2 ≤ 0 := by
        by_contra! bad
        exact no (mem_filter.mpr ⟨hp,by omega⟩)
      have q : digits (recover v d t) p = 0 := by simp [digits,z.2.1 _ a]
      simp [f,q,(empty_phase 0 p).1,(empty_phase 1 p).1]
    change |∑ p ∈ S, f p| ≤ _
    rw [← e]
    have r := adjacent_sum 1 (digits (recover v d t)) R (fun _ hp => (mem_filter.mp hp).2)
    norm_num only [sub_self] at r
    exact (abs_sum_le_sum_abs _ _).trans r
  have qeq : (n:ℝ)*(q 0+q 1) = (n:ℝ)/2 := by rw [RotorTwoSites.pair_probability];ring
  rw [readout_all h,readout_all h]
  push_cast
  rw [abs_le] at a b u adj ⊢
  constructor <;> linarith only [a,b,u,adj,qeq]

end RotorGrid
end
#print axioms RotorGrid.grid_error
#print axioms RotorGrid.grid_pair
