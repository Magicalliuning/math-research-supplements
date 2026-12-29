import LinearTriple
import SplitThree

/-!
Splitting the return package between the two donor groups.
Liuning Peng with OpenAI Codex, following @Alex-Bouchet #3265117.
-/
namespace Savings.Linear
open Finset
variable {s b c x y : ℕ} {B : Bag}

lemma choose_low (pb : 1 ≤ b) (hs : 64*b ≤ s) (cs : c+b = 2*s)
    (leg : Legal c B) (bad : B.sum < s) (units : 2 ≤ c-weight B)
    (py : 1 ≤ y) (ys : 2*y < s) :
    ∃ Q R : Bag, B=Q+R ∧ weight Q ≤ y ∧ Legal c (y ::ₘ R) ∧
      loss s (y ::ₘ R) < loss s B ∧ ∀ i ∈ Q, i+1 ≤ 3 := by
  let f := c-weight B
  have cap := leg.cap
  let h := fun i : ℕ => i+1 ≤ f ∧ i+1 ≤ 3
  let L := B.filter h
  let H := B.filter fun i => ¬h i
  have e : L+H=B := Multiset.filter_add_not _ _
  have ep : Pos (L+H) := by rw [e]; exact leg.pos
  have ll := (pos_add.mp ep).1.le
  have yh : y+1 ≤ weight L + f := by
    by_cases ok : y+1 ≤ f
    · omega
    have ec : L.card + H.card = B.card := by rw [← Multiset.card_add,e]
    have ew : L.sum + H.sum = B.sum := by rw [← Multiset.sum_add,e]
    have bound : f + B.sum + B.card = c := by dsimp [f]; unfold weight at cap ⊢; omega
    have h2 : 2 ≤ f := units
    by_cases three : 3 ≤ f
    · have q := card_cost (B:=H) (a:=3) (fun i hi => by
        have no : ¬ h i := (Multiset.mem_filter.mp hi).2
        unfold h at no; omega)
      unfold weight; omega
    · have q := card_cost (B:=H) (a:=2) (fun i hi => by
        have no : ¬ h i := (Multiset.mem_filter.mp hi).2
        unfold h at no; omega)
      unfold weight; omega
  obtain ⟨Q,U,qu,wq,small⟩ := take L (by omega) yh (by have : 2 ≤ f := units; omega)
    (fun i hi => (show h i from (Multiset.mem_filter.mp hi).2).1)
  have orig : B=Q+(U+H) := by rw [← e,qu,add_assoc]
  have pos := leg.pos
  rw [orig,pos_add] at pos
  have gain : Q.sum < y := by
    by_cases z : Q.card=0
    · rw [Multiset.card_eq_zero.mp z];simp;omega
    · unfold weight at wq;omega
  refine ⟨Q,U+H,orig,by omega,⟨pos_cons.mpr ⟨py,pos.2⟩,?_⟩,?_,?_⟩
  · dsimp [f] at small
    rw [orig,weight_add] at small cap
    rw [weight_cons]; omega
  · simp only [orig,Multiset.sum_add] at bad
    simp only [loss,Multiset.sum_cons,orig,Multiset.sum_add]
    omega
  · intro i hi
    have hL : i ∈ L := by rw [qu]; simp [hi]
    exact (show h i from (Multiset.mem_filter.mp hL).2).2

lemma split_return (Q : Bag) (small : ∀ i ∈ Q, i+1 ≤ 3)
    (bound : weight Q ≤ x) (room : 2*b+2 ≤ x) :
    ∃ U V : Bag, Q=U+V ∧ weight U ≤ x-b ∧ weight V ≤ x-b := by
  by_cases low : weight Q ≤ x-b
  · exact ⟨Q,0,by simp,low,by simp [weight]⟩
  obtain ⟨U,V,e,w,le⟩ := take (t:=x-b+1) Q (by omega) (by omega) (by omega) small
  rw [e,weight_add] at bound
  exact ⟨U,V,e,by omega,by omega⟩
end Savings.Linear
