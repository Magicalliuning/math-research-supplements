import Splice
import Layers

/-!
Disjoint realization of demands of size at least the largest label.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou.
-/
open Finset
namespace PrescribedSums
open PositiveBlocks (row tri tri_twice tri_step)

def Fits (n : ℕ) (A : Bag) : Prop :=
  ∃ P : Bins, P.map Multiset.sum = A ∧ P.sum ≤ row n

lemma Problem.fit (p : Problem) : Fits (p.D+p.k) p.A := by
  obtain ⟨V,g,fix⟩ := p.closed
  let low := ∑ i, ({p.D - p.x V i} : Bag)
  let real := labels p.D (range p.k)
  have top : (∑ i, ({p.D+1+p.y V i} : Bag)) = real + labels p.D V := by
    rw [p.cover_high V g (fun i => ({p.D+1+i} : Bag)),p.complete_high V g fix,fix]
    rfl
  have sol := realize_pairs (fun i => p.D-p.x V i) (fun i => p.D+1+p.y V i)
    (fun i => Nat.sub_pos_of_lt (p.boundX V g i).1) (fun _ => by omega)
  rw [p.wants V g, top,← add_assoc] at sol
  obtain ⟨P,assigned,cov,_⟩ := cancel_common (labels p.D V) (X:=low+real) sol
  have le : low ≤ row p.D := by
    have sub : p.lowPos V ⊆ range p.D := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (p.boundX V g j).1
    change (∑ i, ({p.D-p.x V i} : Bag)) ≤ _
    rw [← sum_image (f:=fun i => ({p.D-i} : Bag)) (g:=p.x V) (p.injX V).injOn]
    calc
      _ ≤ ∑ i ∈ range p.D, ({p.D-i} : Bag) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Multiset.zero_le _)
      _ = row p.D := by
        rw [row,← sum_range_reflect (fun i => ({i+1} : Bag)) p.D]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show p.D-1-i+1=p.D-i by omega]
  have eq : row (p.D+p.k) = row p.D + real := by
    rw [row,sum_range_add]
    unfold real row labels
    congr 1
    exact sum_congr rfl fun i _ => by rw [show p.D+i+1=p.D+1+i by omega]
  exact ⟨P,assigned,by rw [cov,eq]; exact add_le_add le le_rfl⟩

theorem large_fits (n : ℕ) (A : Bag) (hi : ∀ v ∈ A, n < v)
    (room : A.sum < tri n) : Fits n A := by
  have lower : A.card * (n+1) ≤ A.sum := by
    clear room
    induction A using Multiset.induction_on with
    | empty => simp
    | cons v A ih =>
      have h := ih (fun w hw => hi w (by simp [hw]))
      have := hi v (by simp)
      rw [Multiset.card_cons,Multiset.sum_cons,Nat.succ_mul]
      omega
  have e := tri_twice n
  have space : 2*A.card < n := by
    exact Nat.lt_of_mul_lt_mul_right (show (2*A.card)*(n+1) < n*(n+1) by nlinarith)
  let p : Problem := {
    D := n-A.card
    k := A.card
    A := A
    count := rfl
    large := by rw [Nat.sub_add_cancel (by omega : A.card ≤ n)]; exact hi
    space := by omega
    room := by rw [Nat.sub_add_cancel (by omega : A.card ≤ n)]; omega
  }
  have h := p.fit
  change Fits (n-A.card+A.card) A at h
  rwa [Nat.sub_add_cancel (by omega : A.card ≤ n)] at h

theorem Fits.insert {n : ℕ} {A : Bag} (fit : Fits n A) :
    Fits (n+1) ((n+1) ::ₘ A) := by
  obtain ⟨P,h,le⟩ := fit
  refine ⟨({n+1} : Bag) ::ₘ P,by simp [h],?_⟩
  rw [Multiset.sum_cons,row,sum_range_succ,add_comm]
  exact add_le_add le le_rfl

theorem fits (n : ℕ) (A : Bag) (hi : ∀ v ∈ A, v = 0 ∨ n ≤ v)
    (room : A.sum < tri n) : Fits n A := by
  induction A using Multiset.strongInductionOn generalizing n with
  | _ A ih =>
    by_cases zero : 0 ∈ A
    · obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem zero
      have f := ih R (by rw [e]; exact Multiset.lt_cons_self _ _) n (fun v hv => hi v (by rw [e];simp [hv]))
        (by rw [e,Multiset.sum_cons] at room; omega)
      obtain ⟨P,h,le⟩ := f
      exact ⟨(0 : Bag) ::ₘ P,by simp [h,e],by simpa using le⟩
    by_cases used : n ∈ A
    · cases n with
      | zero => contradiction
      | succ n =>
        obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem used
        rw [e]
        apply Fits.insert
        apply ih R (by rw [e];exact Multiset.lt_cons_self _ _)
        · intro v hv
          have := hi v (by rw [e];simp [hv])
          omega
        · rw [e,Multiset.sum_cons,tri_step] at room
          omega
    apply large_fits n A _ room
    intro v hv
    have nz : v ≠ 0 := by rintro rfl; contradiction
    have ne : v ≠ n := by rintro rfl; contradiction
    have := hi v hv
    omega

end PrescribedSums
