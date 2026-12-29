import Positive
import Mathlib.Data.Nat.Find

/-!
Balancing with one missing value. Liuning Peng with OpenAI Codex.
The sum of squares objective is also used in OMA PR 394521 by @dataventurex.
Rows here have unrestricted lengths, with transfers of single items allowed.
-/
open Finset

namespace Hole
abbrev Bag := Multiset ℕ
variable {m : ℕ} {B : Fin m → Bag} {s : Bag}

def energy (B : Fin m → Bag) := ∑ i, (B i).sum ^ 2

structure Optimal (s : Bag) (B : Fin m → Bag) : Prop where
  cover : ∑ i, B i = s
  best : ∀ C : Fin m → Bag, (∑ i, C i) = s → energy B ≤ energy C

theorem minimizing (hm : 1 ≤ m) (s : Bag) : ∃ B : Fin m → Bag, Optimal s B := by
  classical
  let P (e : ℕ) := ∃ B : Fin m → Bag, (∑ i, B i) = s ∧ energy B = e
  have ok : ∃ e, P e := by
    let i : Fin m := ⟨0,hm⟩
    let B := fun j => if j = i then s else (0 : Bag)
    exact ⟨energy B,B,by simp [B],rfl⟩
  obtain ⟨B,hb,he⟩ := Nat.find_spec ok
  exact ⟨B,hb,fun C hc => he.trans_le (Nat.find_min' ok ⟨C,hc,rfl⟩)⟩

theorem Optimal.mem (h : Optimal s B) {i v} (e : v ∈ B i) : v ∈ s :=
  h.cover ▸ Multiset.mem_sum.mpr ⟨i,mem_univ _,e⟩

theorem Optimal.locate (h : Optimal s B) {v} (e : v ∈ s) : ∃ i, v ∈ B i := by
  rw [← h.cover] at e
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp e
  exact ⟨i,hi⟩

theorem Optimal.unique (h : Optimal s B) (dup : s.Nodup) {i j v}
    (hi : v ∈ B i) (hj : v ∈ B j) : i = j := by
  by_contra bad
  have e : s = B i + (B j + ∑ k ∈ ((univ : Finset (Fin m)).erase i).erase j, B k) := by
    rw [add_sum_erase _ B (mem_erase.mpr ⟨Ne.symm bad,mem_univ _⟩),
      add_sum_erase _ B (mem_univ _),h.cover]
  rw [e, Multiset.nodup_add] at dup
  exact Multiset.disjoint_left.mp dup.2.2 hi (Multiset.mem_add.mpr (.inl hj))

theorem edit {A : Type} [AddCommMonoid A] (F G : Fin m → A)
    (i j : Fin m) (ij : i ≠ j) (same : ∀ k, k ≠ i → k ≠ j → F k = G k) :
    (∑ k, F k) = F i + F j + ∑ k ∈ ((univ : Finset (Fin m)).erase i).erase j, G k := by
  let S := ((univ : Finset (Fin m)).erase i).erase j
  have eq : ∑ k ∈ S, G k = ∑ k ∈ S, F k := by
    apply sum_congr rfl
    intro k hk
    exact (same k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1).symm
  rw [eq,add_assoc,add_sum_erase _ F (mem_erase.mpr ⟨Ne.symm ij,mem_univ _⟩),
    add_sum_erase _ F (mem_univ _)]

theorem Optimal.change (h : Optimal s B) {i j : Fin m} (ij : i ≠ j)
    {L R : Bag} (total : B i + B j = L+R) :
    (B i).sum^2+(B j).sum^2 ≤ L.sum^2+R.sum^2 ∧
    ((B i).sum^2+(B j).sum^2 = L.sum^2+R.sum^2 →
      ∃ C : Fin m → Bag, Optimal s C ∧ C i = L ∧ C j = R ∧
        ∀ k, k ≠ i → k ≠ j → C k = B k) := by
  let C := fun k => if k = i then L else if k = j then R else B k
  have ci : C i = L := by simp [C]
  have cj : C j = R := by simp [C, ij.symm]
  have same (k) (ki : k ≠ i) (kj : k ≠ j) : C k = B k := by simp [C,ki,kj]
  have cover : ∑ k, C k = s := by
    rw [edit C B i j ij same,ci,cj,← total,← edit B B i j ij (fun _ _ _ => rfl),h.cover]
  have w := h.best C cover
  let E := fun k => (B k).sum ^ 2
  have e₁ := edit E E i j ij (fun _ _ _ => rfl)
  have e₂ := edit (fun k => (C k).sum^2) E i j ij (fun k ki kj => by rw [same k ki kj])
  unfold energy at w
  simp only [E,ci,cj] at e₁ e₂
  refine ⟨by omega,fun eq => ⟨C,⟨cover,?_⟩,ci,cj,same⟩⟩
  intro D hd
  refine le_trans ?_ (h.best D hd)
  unfold energy
  omega

def token (x : ℕ) : Bag := if x = 0 then 0 else {x}

lemma token_sum (x : ℕ) : (token x).sum = x := by
  unfold token
  split <;> simp_all

lemma remove {X : Bag} {x : ℕ} (h : x = 0 ∨ x ∈ X) : ∃ U : Bag, X = token x + U := by
  by_cases zero : x = 0
  · exact ⟨X,by simp [token,zero]⟩
  obtain ⟨U,eq⟩ := Multiset.exists_cons_of_mem (h.resolve_left zero)
  exact ⟨U, by rw [eq,token,if_neg zero,Multiset.singleton_add]⟩

theorem Optimal.bound (h : Optimal s B) {i j : Fin m} {x y : ℕ}
    (hx : x = 0 ∨ x ∈ B i) (hy : y ∈ B j) (xy : x < y) :
    (B j).sum + x ≤ (B i).sum + y := by
  by_cases same : i = j
  · subst j; omega
  obtain ⟨L,e⟩ := remove hx
  obtain ⟨R,f⟩ := remove (.inr hy)
  have c := (h.change (i:=i) (j:=j) (L:=token y + L) (R:=token x + R) same
    (by rw [e,f]; ac_rfl)).1
  simp only [e,f,Multiset.sum_add,token_sum] at c ⊢
  by_contra! bad
  nlinarith only [c,mul_pos (Nat.sub_pos_of_lt xy) (Nat.sub_pos_of_lt (show L.sum < R.sum by omega)),
    Nat.sub_add_cancel xy.le,Nat.sub_add_cancel (show L.sum ≤ R.sum by omega)]

end Hole
