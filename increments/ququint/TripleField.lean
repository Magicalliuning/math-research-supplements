import IntegrateGrid

/-!
# Integrating symmetric third differences on the five-by-five grid
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintIntegrate
variable {A : Type*} [AddCommGroup A]

def diff (z : F2 → A) (u x : F2) := z (x+u) - z x
def third (z : F2 → A) (x u v w : F2) := diff (diff (diff z u) v) w x

structure Coherent (S : F2 → F2 → F2 → F2 → A) : Prop where
  swap : ∀ x u v w, S x u v w = S x v u w
  last : ∀ x u v w, S x u v w = S x u w v
  coc : ∀ x u v w t, S x u v (w+t) = S x u v w + S (x+w) u v t

lemma diff_comm (z : F2 → A) (u v : F2) : diff (diff z u) v = diff (diff z v) u := by
  funext x
  unfold diff
  rw [show x+v+u=x+u+v by abel]
  abel

lemma coherent_third (z : F2 → A) : Coherent (third z) where
  swap x u v w := by unfold third; rw [diff_comm z u v]
  last x u v w := by unfold third; rw [diff_comm (diff z u) v w]
  coc x u v w t := by
    unfold third
    simp only [diff,add_assoc]
    abel

variable {S : F2 → F2 → F2 → F2 → A}

lemma vanishes (hs : Coherent S) (x u v) : S x u v 0 = 0 := by
  have h := hs.coc x u v 0 0
  simp only [add_zero] at h
  exact (add_left_cancel (show S x u v 0 + S x u v 0 = S x u v 0 + 0 by rw [← h,add_zero]))

lemma cocycle (hs : Coherent S) (i x y z) :
    S 0 i x y + S 0 i (x+y) z = S 0 i y z + S 0 i x (y+z) := by
  have e : S 0 i (x+y) z = S 0 i y z + S y i x z := by
    rw [hs.last 0 i (x+y) z,add_comm x y,hs.coc,zero_add,
      hs.last 0 i z y,hs.last y i z x]
  rw [e,hs.coc 0 i x y z,zero_add]
  abel

def Lift (C : F2 → F2 → A) (b : F2 → A) :=
  ∀ x y, b (x+y) = b x + b y + C x y

lemma liftPair (div : DivFive A) (hs : Coherent S) (i) :
    ∃ b : F2 → A, Lift (S 0 i) b := by
  have sc := cocycle hs i
  have flat : Flat (fun x => S 0 i x e) (fun x => S 0 i x f) e f := by
    intro x
    dsimp only
    rw [sc x e f,sc x f e,hs.last 0 i e f,add_comm e f]
  obtain ⟨b,r,s,h0,he,hf⟩ := integrate div flat
  have extend {v : F2} {k : A} (h : ∀ x, b (x+v) = b x+(S 0 i x v-k))
      (x y) (hy : b (x+y) = b x + b y + S 0 i x y) :
      b (x+(y+v)) = b x + b (y+v) + S 0 i x (y+v) := by
    rw [← add_assoc x,h (x+y),hy,h y]
    have hc := sc x y v
    calc
      _ = b x + b y - k + (S 0 i x y + S 0 i (x+y) v) := by abel
      _ = _ := by rw [hc]; abel
  refine ⟨b,?_⟩
  intro x
  exact generate (fun y => b (x+y) = b x+b y+S 0 i x y)
    (by rw [add_zero,h0,vanishes hs,add_zero,add_zero]) (extend he x) (extend hf x)

def periodSum (S : F2 → F2 → F2 → F2 → A) (i j : F2) :=
  walk (S 0 i j) j 0 5

lemma period_eq (hs : Coherent S) {b} {i} (h : Lift (S 0 i) b) (j) :
    periodSum S i j = -((5:ℕ) • b j) := by
  have aux (n : ℕ) :
      walk (S 0 i j) j 0 n = b (n • j) - b 0 - n • b j := by
    induction n with
    | zero => simp [walk]
    | succ n ih =>
      rw [walk,ih,zero_add,succ_nsmul,h,succ_nsmul,hs.last 0 i j]
      abel
  unfold periodSum
  rw [aux,five,sub_self,zero_sub]

lemma adjust {C : F2 → F2 → A} {b} (hb : Lift C b) (r : A) (hr : (5:ℕ) • r = 0) :
    Lift C (fun x => b x + (x 1).val • r) := by
  intro x y
  dsimp only
  have k := Nat.div_add_mod ((x 1).val+(y 1).val) 5
  have he : ((x 1+y 1).val) • r = (x 1).val • r + (y 1).val • r := by
    rw [ZMod.val_add,← add_smul]
    conv_rhs => rw [← k,add_smul,mul_comm 5,mul_smul,hr,smul_zero,zero_add]
  rw [hb,Pi.add_apply,he]
  abel
end QuquintIntegrate
