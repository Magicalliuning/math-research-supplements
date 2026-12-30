import LineForm

/-!
# Joint concentration of two distinct lag products
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
namespace QuquintPeak
noncomputable section

def col (p : F2 → ℝ) (u : F2) := ∑ x, p (x+u)*p x
def c (p : F2 → ℝ) := ∑ x, p x ^ 2
def maxOn (p : F2 → ℝ) (u : F2) (v : ℝ) :=
  (∃ x, v = p x*p (x+u)) ∧ ∀ x, p x*p (x+u) ≤ v

lemma attained (p : F2 → ℝ) (u : F2) : ∃ v, maxOn p u v := by
  obtain ⟨x,_,h⟩ := (univ : Finset F2).exists_max_image (fun y => p y * p (y+u)) univ_nonempty
  exact ⟨_,⟨x,rfl⟩,fun y => h y (mem_univ y)⟩

lemma diffuse (p : F2 → ℝ) (hn : ∑ i, p i = 1)
    (x y z t : F2) (a : x ≠ y) (b : x ≠ z) (d : x ≠ t)
    (e : y ≠ z) (g : y ≠ t) (h : z ≠ t) :
    p x*p y + p z*p t ≤ 21/40*c p - 99/20000 := by
  let A : Finset F2 := {x,y,z,t}
  let r := fun i => if i ∈ A then (1:ℝ)/20 else 21/20
  have point (i) : 0 ≤ r i * (p i)^2 - (1/50)*p i +
      (if i ∈ A then (1:ℝ)/500 else 1/10000) := by
    by_cases hi : i ∈ A
    · simp only [r,if_pos hi]
      nlinarith only [sq_nonneg (p i-1/5)]
    · simp only [r,if_neg hi]
      nlinarith only [sq_nonneg (p i - 1/100), sq_nonneg (p i)]
  have eq (i : F2) :
      21/20 * (p i)^2 - (1/50)*p i + 1/10000 +
        (if i ∈ A then 19/10000-(p i)^2 else 0) ≥ 0 := by
    have k := point i
    by_cases hi : i ∈ A <;> simp only [r,hi,if_true,if_false] at k ⊢ <;> linarith
  have u := sum_nonneg (s := univ) (fun i _ => eq i)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hn,
    sum_const,card_univ,show Fintype.card F2=25 by simp [F2,ZMod.card],nsmul_eq_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter] at u
  unfold A at u
  rw [sum_insert (by simp only [mem_insert,mem_singleton];tauto),
    sum_insert (by simp only [mem_insert,mem_singleton];tauto),sum_pair h] at u
  push_cast at u
  unfold c
  linarith only [u,sq_nonneg (p x-p y),sq_nonneg (p z-p t)]

def L (u : F2) := QuquintAlignment.ray (QuquintAlignment.normal u)
def shifts (u : F2) := insert (0:F2) (L u)
def R (p : F2 → ℝ) (u x : F2) := ∑ v ∈ shifts u, p (x+v)

lemma member (u v : F2) : v ∈ shifts u ↔ QuquintAlignment.normal u v = 0 := by
  simp only [shifts,L,QuquintAlignment.ray,S,mem_insert,mem_filter,mem_erase,mem_univ,and_true]
  by_cases h : v = 0
  · simp [h,QuquintAlignment.normal]
  · simp [h]

lemma size {u : F2} (h : u ≠ 0) : (shifts u).card = 5 := by
  rw [shifts,card_insert_of_notMem (by simp [L,QuquintAlignment.ray,S])]
  exact congrArg Nat.succ (QuquintAlignment.normalSize h)

lemma add_in {u v w : F2} (hv : v ∈ shifts u) (hw : w ∈ shifts u) :
    v + w ∈ shifts u := by
  rw [member,QuquintAlignment.normalAdd,(member _ _).mp hv,(member _ _).mp hw,zero_add]

lemma permR (p : F2 → ℝ) (u x v : F2) (hv : v ∈ shifts u) :
    R p u (x+v) = R p u x := by
  have nz : QuquintAlignment.normal u (-v) = 0 := by
    have h := QuquintAlignment.normalAdd u v (-v)
    rw [add_neg_cancel,(member _ _).mp hv,zero_add] at h
    rw [← h]
    simp [QuquintAlignment.normal]
  unfold R
  refine sum_bij (fun w _ => v+w) (fun w hw => add_in hv hw)
    (fun _ _ _ _ e => add_left_cancel e) ?_ (fun w _ => by rw [add_assoc])
  intro w hw
  exact ⟨-v+w,add_in ((member _ _).mpr nz) hw,by abel⟩

lemma evenCol (p : F2 → ℝ) (u : F2) : col p (-u) = col p u := by
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x => ?_
  simp only [Equiv.subRight_apply,sub_add_cancel,← sub_eq_add_neg,mul_comm]

lemma toFour {u : F2} (hu : u ≠ 0) :
    L u = {u, -u, u+u, -(u+u)} := by
  apply eq_of_subset_of_card_le
  · intro v hv
    simpa only [mem_insert,mem_singleton] using QuquintAlignment.normalLine hu v hv
  · rw [show (L u).card=4 from QuquintAlignment.normalSize hu]
    exact le_trans (card_insert_le _ _) (by
      have h := card_insert_le (-u) ({u+u,-(u+u)} : Finset F2)
      have e := card_insert_le (u+u) ({-(u+u)} : Finset F2)
      rw [card_singleton] at e
      omega)

lemma fourSum {u : F2} (hu : u ≠ 0) (F : F2 → ℝ) (hf : ∀ x, F (-x)=F x) :
    (∑ v ∈ L u, F v) = 2*(F u + F (u+u)) := by
  have ne : u ≠ -u ∧ u ≠ u+u ∧ u ≠ -(u+u) ∧ -u ≠ u+u ∧ -u ≠ -(u+u) ∧ u+u ≠ -(u+u) := by
    revert hu
    generalize u = x
    revert x
    decide +kernel
  rw [toFour hu,sum_insert (by simp only [mem_insert,mem_singleton];tauto),
    sum_insert (by simp only [mem_insert,mem_singleton];tauto),sum_pair ne.2.2.2.2.2,hf,hf]
  ring

lemma first_moment (p : F2 → ℝ) (hn : ∑ i, p i = 1) {u : F2} (hu : u ≠ 0) :
    ∑ x, R p u x = 5 := by
  unfold R
  rw [sum_comm]
  have h (v) : (∑ x, p (x+v)) = 1 :=
    (Fintype.sum_equiv (Equiv.addRight v) _ p fun _ => rfl).trans hn
  simp_rw [h]
  rw [sum_const,size hu]
  norm_num

lemma row_moment (p : F2 → ℝ) {u : F2} (hu : u ≠ 0) :
    (∑ x, R p u x ^ 2) = 5*(c p + 2*(col p u+col p (u+u))) := by
  have e (x) :
      R p u x ^ 2 = ∑ v ∈ shifts u, p (x+v) * R p u (x+v) := by
    rw [sq,show R p u x = ∑ v ∈ shifts u, p (x+v) from rfl,sum_mul]
    exact sum_congr rfl fun v hv => by rw [permR p u x v hv]; rfl
  have h (v) : (∑ x, p (x+v)*R p u (x+v)) = ∑ x, p x * R p u x :=
    Fintype.sum_equiv (Equiv.addRight v) _ (fun x => p x*R p u x) fun _ => rfl
  have g : (∑ x, p x * R p u x) = ∑ v ∈ shifts u, col p v := by
    unfold R col
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => mul_comm _ _
  simp_rw [e]
  rw [sum_comm]
  simp_rw [h,g]
  rw [sum_const,size hu,nsmul_eq_mul,shifts,sum_insert (by simp [L,QuquintAlignment.ray,S]),
    fourSum hu _ (evenCol p)]
  have h0 : col p 0 = c p := by simp [col,c,sq]
  rw [h0]
  norm_num
end
end QuquintPeak
