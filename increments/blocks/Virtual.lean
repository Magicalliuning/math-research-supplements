import Demands

/-!
Finite tail order and truncation of the set of virtual labels.
Liuning Peng with OpenAI Codex. See PrescribedSums.md for the argument
and the source in Chen, Fu, Wang and Zhou.
-/
open Finset
namespace PrescribedSums
abbrev Indices := Finset ℕ

def Beyond (X Y : Indices) : Prop := ∀ k, after X k ≤ after Y k

lemma Beyond.size {X Y : Indices} (h : Beyond X Y) : X.card ≤ Y.card := by
  simpa [after] using h 0

lemma Beyond.trans {X Y Z : Indices} (u : Beyond X Y) (v : Beyond Y Z) : Beyond X Z :=
  fun k => (u k).trans (v k)

def total (S : Indices) := ∑ i ∈ S, i

lemma above_sum {S : Indices} {M : ℕ} (h : ∀ i ∈ S, i < M) :
    (∑ k ∈ range M, after S k) = total S + S.card := by
  simp only [after,card_filter]
  rw [sum_comm]
  have e (i) (hi : i ∈ S) :
      (∑ k ∈ range M, if k ≤ i then 1 else 0) = i+1 := by
    rw [← card_filter,show (range M).filter (· ≤ i) = range (i+1) by
      ext x; have := h i hi; simp; omega,card_range]
  rw [sum_congr rfl e,sum_add_distrib]
  simp [total]

lemma strict_total {S T : Indices} (h : Beyond S T) (ne : S ≠ T) :
    total S + S.card < total T + T.card := by
  have ex : ∃ k, after S k < after T k := by
    by_contra! bad
    exact ne (ext_after (fun k => le_antisymm (h k) (bad k)))
  obtain ⟨k,hk⟩ := ex
  let M := total S + total T + k + 1
  have left (A : Indices) (i) (hi : i ∈ A) : i ≤ total A :=
    single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
  have u (i) (hi : i ∈ S) : i < M := by have := left _ _ hi; unfold M; omega
  have v (i) (hi : i ∈ T) : i < M := by have := left _ _ hi; unfold M; omega
  rw [← above_sum u, ← above_sum v]
  exact sum_lt_sum (fun k _ => h k) ⟨k,mem_range.mpr (by unfold M; omega),hk⟩

lemma truncate_dominating {X Y : Indices} {cap : ℕ}
    (h : Beyond X Y) (cx : X.card ≤ cap) (cy : cap ≤ Y.card) :
    ∃ Z : Indices, Z ⊆ Y ∧ Z.card = cap ∧ Beyond X Z := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases cy.eq_or_lt with e|lt
    · exact ⟨Y,Subset.refl _,e.symm,h⟩
    have pos := card_pos.mp (show 0 < Y.card by omega)
    let u := Y.min' pos
    have mem : u ∈ Y := min'_mem Y pos
    have size := card_erase_of_mem mem
    have dom : Beyond X (Y.erase u) := by
      intro k
      rcases le_or_gt k u with ku|uk
      · have e : (Y.erase u).filter (k ≤ ·) = Y.erase u := by
          apply filter_true_of_mem
          intro i hi
          exact ku.trans (min'_le Y i (mem_erase.mp hi).2)
        rw [after,after,e]
        have := card_filter_le X (k ≤ ·)
        omega
      · have e : (Y.erase u).filter (k ≤ ·) = Y.filter (k ≤ ·) := by
          ext i; simp; grind
        rw [after,after,e]; exact h k
    obtain ⟨Z,hz,sz,dz⟩ := ih _ (erase_ssubset mem) dom (by omega)
    exact ⟨Z,hz.trans (erase_subset _ _),sz,dz⟩

def labels (D : ℕ) (V : Indices) : Bag :=
  ∑ i ∈ V, ({D+1+i} : Bag)

lemma labels_card (D : ℕ) (V : Indices) : (labels D V).card = V.card := by
  simp [labels,Multiset.card_sum]
lemma labels_sum (D : ℕ) (V : Indices) : (labels D V).sum = (D+1)*V.card + total V := by
  simp only [labels,Multiset.sum_sum,Multiset.sum_singleton]
  rw [sum_add_distrib]; simp [total,mul_comm]
lemma labels_tail (D : ℕ) (V : Indices) (w : ℕ) :
    ge (labels D V) w = after V (w-(D+1)) := by
  let F : Bag →+ ℕ :=
    { toFun := fun A => ge A w
      map_zero' := by simp [ge]
      map_add' := fun A B => ge_add A B w }
  have one (v : ℕ) : F {v} = if w ≤ v then 1 else 0 := by
    change (Multiset.filter (fun x => w ≤ x) (v ::ₘ 0)).card = _
    rw [Multiset.filter_cons]; split <;> simp
  change F (labels D V) = _
  rw [labels,map_sum,after,card_filter]
  apply sum_congr rfl
  intro i _
  rw [one]
  split_ifs <;> omega

lemma weight_growth {V W : Indices} (D k : ℕ) (h : Beyond V W)
    (vl : ∀ i ∈ V, k ≤ i) (wl : ∀ i ∈ W, k ≤ i) :
    (labels D V).sum + (D+1+k)*W.card ≤ (labels D W).sum + (D+1+k)*V.card := by
  have layer (S : Indices) (hs : ∀ i ∈ S, k ≤ i) :
      ∑ i ∈ range k, after S i = k*S.card := by
    calc
      _ = ∑ _i ∈ range k, S.card := by
        apply sum_congr rfl
        intro i hi
        unfold after
        rw [filter_true_of_mem (fun j hj => (mem_range.mp hi).le.trans (hs j hj))]
      _ = _ := by simp
  let M := total V + total W + 1
  have bound (S : Indices) (i) (hi : i ∈ S) : i ≤ total S :=
    single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
  have va (i) (hi : i ∈ V) : i < k+1+M := by have := bound _ _ hi; unfold M; omega
  have wa (i) (hi : i ∈ W) : i < k+1+M := by have := bound _ _ hi; unfold M; omega
  have e := above_sum va
  have f := above_sum wa
  rw [sum_range_add,sum_range_succ,layer V vl] at e
  rw [sum_range_add,sum_range_succ,layer W wl] at f
  have vk : after V k = V.card := by unfold after; rw [filter_true_of_mem vl]
  have wk : after W k = W.card := by unfold after; rw [filter_true_of_mem wl]
  have le : (∑ i ∈ range M, after V (k+1+i)) ≤ ∑ i ∈ range M, after W (k+1+i) :=
    sum_le_sum fun _ _ => h _
  rw [labels_sum,labels_sum]
  nlinarith only [e,f,vk,wk,le]

end PrescribedSums
