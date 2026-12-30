import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A secant proof for the Bernoulli interpolation in Yaming Yu,
-- Bernoulli 23(4B) (2017), 3685-3710, equation (41).
namespace BerryKernel
noncomputable section

def blend (a x y : ℝ) := a*x+(1-a)*y
def unit (x : ℝ) : Prop := 0 < x ∧ x < 1
def Jensen (f : ℝ → ℝ) : Prop :=
  ∀ x y a : ℝ, unit x → unit y → 0 ≤ a → a ≤ 1 →
    f (blend a x y) ≤ blend a (f x) (f y)
abbrev rise (p s : ℝ) := (p*s+1)/(s+1)
abbrev fall (p s : ℝ) := p*s/(s+1)
def update (s : ℝ) (f : ℝ → ℝ) (p : ℝ) :=
  blend p (f (rise p s)) (f (fall p s))

lemma between {x y a : ℝ} (hx : unit x) (hy : unit y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    unit (blend a x y) := by
  unfold blend
  rcases le_total x y with e|e
  · have r := mul_nonneg ha (sub_nonneg.mpr e)
    have l := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr e)
    exact ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have r := mul_nonneg ha (sub_nonneg.mpr e)
  have l := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr e)
  exact ⟨by linarith [hy.1],by linarith [hx.2]⟩

lemma blend_order {x y a u v : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : x ≤ u) (hy : y ≤ v) :
    blend a x y ≤ blend a u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha1))

lemma up {p s : ℝ} (hp : unit p) (hs : 0 < s) : unit (rise p s) := by
  obtain ⟨u,v⟩ := hp
  unfold rise
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩
lemma down {p s : ℝ} (hp : unit p) (hs : 0 < s) : unit (fall p s) := by
  obtain ⟨u,v⟩ := hp
  unfold fall
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩

lemma posterior_mean {p s : ℝ} (hs : 0 < s) : blend p (rise p s) (fall p s) = p := by
  unfold blend rise fall
  field_simp
  ring

lemma secant {f : ℝ → ℝ} (hf : Jensen f) {x y s : ℝ} (hx : unit x) (hy : unit y)
    (hs : 0 < s) (le : x ≤ y) :
    f (rise x s)-f (fall x s) ≤ f (rise y s)-f (fall y s) := by
  let u := fall x s
  let v := rise y s
  have e : u < v := (div_lt_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr (by nlinarith)
  have ht : u ≤ fall y s := (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr
    (mul_le_mul_of_nonneg_right le hs.le)
  have hu : fall y s ≤ v := (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr
    (le_add_of_nonneg_right zero_le_one)
  let a := (fall y s-u)/(v-u)
  have d := sub_pos.mpr e
  have h0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) d.le
  have h1 : a ≤ 1 := (div_le_one d).mpr (by linarith)
  have heq : a*(v-u) = fall y s-u := div_mul_cancel₀ _ d.ne'
  have tot : rise x s + fall y s = v+u := by
    unfold u v rise fall
    ring
  have b1 : blend a v u = fall y s := by unfold blend; linarith only [heq]
  have b2 : blend a u v = rise x s := by unfold blend; linarith only [tot,heq]
  have inU := down hx hs
  have inV := up hy hs
  have i1 := hf v u a inV inU h0 h1
  have i2 := hf u v a inU inV h0 h1
  rw [b1] at i1
  rw [b2] at i2
  unfold blend at i1 i2
  change f (rise x s)-f u ≤ f v-f (fall y s)
  linarith only [i1,i2]

def steeper (f g : ℝ → ℝ) : Prop :=
  ∀ x y, unit x → unit y → x ≤ y → g y - g x ≤ f y - f x

def fork (s : ℝ) (f g : ℝ → ℝ) (p : ℝ) :=
  blend p (f (rise p s)) (g (fall p s))

lemma fork_secant {f g : ℝ → ℝ} (hg : Jensen g) (inc : steeper f g)
    {x y s : ℝ} (hx : unit x) (hy : unit y) (hs : 0 < s) (h : x ≤ y) :
    f (rise x s)-g (fall x s) ≤ f (rise y s)-g (fall y s) := by
  have hxy : rise x s ≤ rise y s :=
    (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr (by nlinarith)
  linarith only [secant hg hx hy hs h,inc _ _ (up hx hs) (up hy hs) hxy]

theorem fork_jensen {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) (inc : steeper f g) {s : ℝ} (hs : 0 < s) :
    Jensen (fork s f g) := by
  intro x y a hx hy ha ha1
  have z := between hx hy ha ha1
  have e1 : rise (blend a x y) s = blend a (rise x s) (rise y s) := by
    unfold rise blend; ring
  have e2 : fall (blend a x y) s = blend a (fall x s) (fall y s) := by
    unfold fall blend; ring
  unfold fork
  rw [e1,e2]
  refine (blend_order z.1.le z.2.le
    (hf _ _ _ (up hx hs) (up hy hs) ha ha1)
    (hg _ _ _ (down hx hs) (down hy hs) ha ha1)).trans ?_
  have hz : 0 ≤ (x-y)*((f (rise x s)-g (fall x s))-(f (rise y s)-g (fall y s))) := by
    rcases le_total x y with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (fork_secant hg inc hx hy hs h))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (fork_secant hg inc hy hx hs h))
  unfold blend
  linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha1)) hz]

theorem fork_wider {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) (inc : steeper f g) {p s t : ℝ}
    (hp : unit p) (hs : 0 < s) (hst : s ≤ t) : fork t f g p ≤ fork s f g p := by
  have ht := hs.trans_le hst
  let a := (s+1)/(t+1)
  have h0 : 0 ≤ a := by unfold a; positivity
  have h1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have e1 : rise p t = blend a (rise p s) p := by
    unfold rise blend a; field_simp; ring
  have e2 : fall p t = blend a (fall p s) p := by
    unfold fall blend a; field_simp; ring
  have u := hg _ _ p (up hp hs) (down hp hs) hp.1.le hp.2.le
  rw [posterior_mean hs] at u
  have r : p ≤ rise p s := (le_div_iff₀ (by positivity : 0 < s+1)).mpr (by linarith [hp.2])
  have m : blend p (f p) (g p) ≤ blend p (f (rise p s)) (g (fall p s)) := by
    unfold blend at u ⊢
    linarith only [u,mul_le_mul_of_nonneg_left (inc _ _ hp (up hp hs) r) hp.1.le]
  unfold fork
  rw [e1,e2]
  refine (blend_order hp.1.le hp.2.le
    (hf _ _ _ (up hp hs) hp h0 h1) (hg _ _ _ (down hp hs) hp h0 h1)).trans ?_
  unfold blend at m ⊢
  linarith only [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr h1)]

theorem update_jensen {f : ℝ → ℝ} (hf : Jensen f) {s : ℝ} (hs : 0 < s) :
    Jensen (update s f) :=
  fork_jensen hf hf (fun _ _ _ _ _ => le_rfl) hs

theorem wider {f : ℝ → ℝ} (hf : Jensen f) {p s t : ℝ}
    (hp : unit p) (hs : 0 < s) (hst : s ≤ t) : update t f p ≤ update s f p :=
  fork_wider hf hf (fun _ _ _ _ _ => le_rfl) hp hs hst

end
end BerryKernel
#print axioms BerryKernel.fork_jensen
#print axioms BerryKernel.fork_wider
#print axioms BerryKernel.update_jensen
#print axioms BerryKernel.wider
