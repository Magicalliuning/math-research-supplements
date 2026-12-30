import OMAStatements.S_two_ququint_maximal_stabilizer_entropy

/-!
# Integration on the five by five periodic grid
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintIntegrate
open OMA.S_two_ququint_maximal_stabilizer_entropy

def e : F2 := ![1,0]
def f : F2 := ![0,1]
lemma five (u : F2) : (5:ℕ) • u = 0 := by
  funext i
  have a : ∀ t : ZMod 5, (5:ℕ) • t = 0 := by decide
  exact a (u i)

lemma split (x : F2) : (x 0).val • e + (x 1).val • f = x := by
  funext i
  fin_cases i <;> simp [e,f,nsmul_eq_mul]

lemma generate (P : F2 → Prop) (h0 : P 0) (he : ∀ x, P x → P (x+e))
    (hf : ∀ x, P x → P (x+f)) (x : F2) : P x := by
  have h (v) (hv : ∀ y, P y → P (y+v)) (y) (hy : P y) (n : ℕ) : P (y + n • v) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul,← add_assoc]
      exact hv _ ih
  have a := h e he 0 h0 (x 0).val
  rw [zero_add] at a
  have b := h f hf _ a (x 1).val
  rwa [split] at b

variable {A : Type*} [AddCommGroup A]

def walk (g : F2 → A) (u x : F2) : ℕ → A
  | 0 => 0
  | n+1 => walk g u x n + g (x+n • u)

def Flat (g h : F2 → A) (u v : F2) :=
  ∀ x, g x + h (x+u) = h x + g (x+v)

lemma reverse {g h : F2 → A} {u v} (a : Flat g h u v) : Flat h g v u := fun x => (a x).symm

lemma slide {g h : F2 → A} {u v} (a : Flat g h u v) (x : F2) (n : ℕ) :
    walk g u x n + h (x + n • u) = h x + walk g u (x+v) n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,walk,succ_nsmul, ← add_assoc x,add_assoc (walk g u x n),
      a (x+n • u),← add_assoc,ih,show x+n • u+v=x+v+n • u by abel, add_assoc]

lemma period {g h : F2 → A} {u v} (a : Flat g h u v) (x : F2) :
    walk g u (x+v) 5 = walk g u x 5 := by
  have hx := slide a x 5
  rw [five,add_zero,add_comm] at hx
  exact (add_left_cancel hx).symm

lemma cycles {g h : F2 → A} (a : Flat g h e f) (x : F2) :
    walk g e x 5 = walk g e 0 5 ∧ walk h f x 5 = walk h f 0 5 := by
  have u : Flat g g e e := fun _ => rfl
  have v : Flat h h f f := fun _ => rfl
  apply generate (fun y => walk g e y 5 = walk g e 0 5 ∧ walk h f y 5 = walk h f 0 5)
  · exact ⟨rfl,rfl⟩
  · exact fun y t => ⟨(period u y).trans t.1,(period (reverse a) y).trans t.2⟩
  · exact fun y t => ⟨(period a y).trans t.1,(period v y).trans t.2⟩

lemma subtract_walk (g : F2 → A) (u x : F2) (c : A) (n : ℕ) :
    walk (fun y => g y - c) u x n = walk g u x n - n • c := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk,walk,ih,succ_nsmul]; abel

lemma next (g : F2 → A) (u x : F2) (hz : walk g u x 5 = 0) (i : ZMod 5) :
    walk g u x (i+1).val = walk g u x i.val + g (x + i.val • u) := by
  have cases5 : ∀ j : ZMod 5, (j+1).val = j.val+1 ∨ ((j+1).val=0 ∧ j.val=4) := by decide
  rcases cases5 i with h | ⟨h,k⟩
  · rw [h,walk]
  · rw [h,k,walk]
    exact hz.symm

lemma primitive {g h : F2 → A} (a : Flat g h e f)
    (hg : ∀ x, walk g e x 5 = 0) (hh : ∀ x, walk h f x 5 = 0) :
    ∃ p : F2 → A, p 0 = 0 ∧
      (∀ x, p (x+e) = p x + g x) ∧ (∀ x, p (x+f) = p x + h x) := by
  let p := fun x : F2 => walk g e 0 (x 0).val + walk h f ((x 0).val • e) (x 1).val
  refine ⟨p,?_,?_,?_⟩
  · simp [p,walk]
  · intro x
    have t := slide (reverse a) ((x 0).val • e) (x 1).val
    rw [split] at t
    have step : ((x 0 + 1).val) • e = (x 0).val • e + e := by
      have aux : ∀ i : ZMod 5, (i+1).val • e = i.val • e + e := by decide
      exact aux _
    simp only [p,Pi.add_apply,show e 0 = 1 by rfl,show e 1 = 0 by rfl,add_zero]
    rw [next g e 0 (hg 0),zero_add,step,add_assoc,← t,add_assoc]
  · intro x
    simp only [p,Pi.add_apply,show f 0 = 0 by rfl,show f 1 = 1 by rfl,add_zero]
    rw [next h f _ (hh _),split,add_assoc]

def DivFive (A : Type*) [AddCommGroup A] := ∀ x : A, ∃ y : A, (5:ℕ) • y = x

theorem integrate (div : DivFive A) {g h : F2 → A} (a : Flat g h e f) :
    ∃ (p : F2 → A) (r s : A), p 0 = 0 ∧
      (∀ x, p (x+e) = p x + (g x-r)) ∧ (∀ x, p (x+f) = p x + (h x-s)) := by
  obtain ⟨r,hr⟩ := div (walk g e 0 5)
  obtain ⟨s,hs⟩ := div (walk h f 0 5)
  have t : Flat (fun x => g x-r) (fun x => h x-s) e f := by
    intro x
    dsimp only
    rw [sub_add_sub_comm,a x,sub_add_sub_comm (h x),add_comm r s]
  obtain ⟨p,hp,p₁,p₂⟩ := primitive t
    (fun x => by rw [subtract_walk,hr,(cycles a x).1,sub_self])
    (fun x => by rw [subtract_walk,hs,(cycles a x).2,sub_self])
  exact ⟨p,r,s,hp,p₁,p₂⟩
end QuquintIntegrate
