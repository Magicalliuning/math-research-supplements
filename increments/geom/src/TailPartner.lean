import WidthCutoff

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Strip

variable {g : ℝ → ℝ} {m b x y z p q : ℝ} {n : ℕ}

def Legal (g : ℝ → ℝ) (m : ℝ) (n : ℕ) : Set (Vec n) :=
  {u | (∀ i, u i ∈ Icc (0:ℝ) 1) ∧ (∑ i, u i) = (n:ℝ)*m ∧
    ∀ i, 2*g (u i) ≤ ∑ j, g (u j)}

def Pass (g : ℝ → ℝ) (m : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∀ u ∈ Legal g m n, 0 ≤ ∑ i, f (u i)

lemma triangle (hx : x ≤ y+z) (hy : y ≤ z+x) (hz : z ≤ x+y) (i : Fin 3) :
    2 * ![x,y,z] i ≤ x + (y + z) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change 2*x ≤ _; linarith
  refine Fin.cases ?_ (fun k => ?_) j
  · change 2*y ≤ _; linarith
  rw [Subsingleton.elim k 0]
  change 2*z ≤ _
  linarith

lemma legal_three (g : ℝ → ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (he : x+y+z = 3*m) (h1 : g x ≤ g y+g z)
    (h2 : g y ≤ g z+g x) (h3 : g z ≤ g x+g y) : ![x,y,z] ∈ Legal g m 3 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    refine Fin.cases hx (fun j => ?_) i
    refine Fin.cases hy (fun k => ?_) j
    rw [Subsingleton.elim k 0]
    exact hz
  · simp [Fin.sum_univ_succ,← add_assoc,he]
  intro i
  have h : (fun j => g (![x,y,z] j)) = ![g x,g y,g z] := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    rw [Subsingleton.elim l 0]; rfl
  change 2*(fun j => g (![x,y,z] j)) i ≤ _
  rw [h]
  simpa [Fin.sum_univ_succ] using triangle h1 h2 h3 i

lemma Cutoff.legal (h : Cutoff g m b) (hg : Width g) {u : Vec 3}
    (hu : ∀ i, u i ∈ Icc (0:ℝ) b) (he : ∑ i, u i = (3:ℝ)*m) :
    u ∈ Legal g m 3 := by
  have hh (i) : u i ∈ Icc (0:ℝ) 1 := ⟨(hu i).1,(hu i).2.trans h.right⟩
  refine ⟨hh,by simpa using he,?_⟩
  intro i
  have hp : (∑ j, u (i.succAbove j)) ≤ 3*m := by
    rw [Fin.sum_univ_succAbove u i] at he
    linarith [(hu i).1]
  rw [Fin.sum_univ_two] at hp
  have hle := h.base hg (hu _) (hu _) hp
  rw [Fin.sum_univ_succAbove (fun j => g (u j)) i,Fin.sum_univ_two]
  linarith [hg.upper (hh i)]

/-- An interval of partners for the upper entry z. -/
structure Partner (g : ℝ → ℝ) (m z p q : ℝ) : Prop where
  lo : 0 ≤ p
  lt : p < q
  hi : q ≤ m
  pair : p+q = 3*m-z
  widths : g p - g q = g z

lemma Cutoff.partner (h : Cutoff g m b) (hg : Width g) (hz : z ∈ Ioo b 1) :
    ∃ p q : ℝ, Partner g m z p q := by
  let s := 3*m-z
  have hs : 0 < s := by unfold s; linarith [h.lo,hz.2]
  have hs' : s ≤ m := by unfold s; linarith [hz.1,h.left]
  have hz' : g z > 0 := hg.pos ⟨h.valid.1.le.trans hz.1.le,hz.2⟩
  let F := fun t => g t - g (s-t)
  have hF : Continuous F := hg.cont.sub (hg.cont.comp (continuous_const.sub continuous_id))
  have hu : g z ≤ F 0 := by unfold F s; rw [sub_zero,hg.start]; linarith [h.tail z hz]
  have hl : F (s/2) < g z := by unfold F; rw [show s-s/2=s/2 by ring,sub_self]; exact hz'
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ s/2)
    hF.continuousOn (show g z ∈ Icc (F (s/2)) (F 0) from ⟨hl.le,hu⟩)
  have hlt : p < s/2 := hp.2.lt_of_ne fun eq => hl.ne (eq ▸ he)
  exact ⟨p,s-p,hp.1,by linarith,by linarith [hp.1],add_sub_cancel _ _,he⟩

lemma Partner.legal (h : Partner g m z p q) (hg : Width g) (hm : m ≤ 1)
    (hz : z ∈ Icc m 1) (hx : x ∈ Icc p q) :
    ![z,x,p+q-x] ∈ Legal g m 3 := by
  let y := p+q-x
  have hy : y ∈ Icc p q := by unfold y; constructor <;> linarith [hx.1,hx.2]
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨h.lo,h.lt.le.trans (h.hi.trans hm)⟩
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨h.lo.trans h.lt.le,h.hi.trans hm⟩
  have hx' : x ∈ Icc (0:ℝ) 1 := Icc_subset_Icc hp.1 hq.2 hx
  have hy' : y ∈ Icc (0:ℝ) 1 := Icc_subset_Icc hp.1 hq.2 hy
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hq.1.trans (h.hi.trans hz.1),hz.2⟩
  have hx1 := hg.anti hp hx' hx.1
  have hx2 := hg.anti hx' hq hx.2
  have hy1 := hg.anti hp hy' hy.1
  have hy2 := hg.anti hy' hq hy.2
  have hz1 := hg.anti hq hz' (h.hi.trans hz.1)
  exact legal_three g hz' hx' hy' (by linarith [h.pair])
    (by linarith [hg.nn hx']) (by linarith [h.widths]) (by linarith [h.widths])

/-- Right endpoints retreat at least as fast as the upper entry advances.
Plateaux of the concave width do not cause a loss in this comparison. -/
lemma Partner.retreat (h : Cutoff g m b) (hg : Width g) {u v : ℝ}
    (hy : y ∈ Ioo b 1) (hz : z ∈ Ioo b 1) (hyz : y < z)
    (h1 : Partner g m y u v) (h2 : Partner g m z p q) :
    q + (z-y) ≤ v := by
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨h1.lo,by linarith [h1.lt,h1.hi,h.hi]⟩
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨h2.lo,by linarith [h2.lt,h2.hi,h.hi]⟩
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨h2.lo.trans h2.lt.le,by linarith [h2.hi,h.hi]⟩
  have hw : q+(z-y) ≤ y := by linarith [h2.pair,h2.lo,h.left,hy.1,h.positive]
  have hy0 := hg.pos (x := y) ⟨h.valid.1.le.trans hy.1.le,hy.2⟩
  have hi := hg.increments (y := q+(z-y)) (z := y) hq
    (show z ∈ Icc (0:ℝ) 1 from ⟨hq.1.trans (by linarith),hz.2.le⟩)
    ⟨by linarith,by linarith⟩ ⟨by linarith,hyz.le⟩ (by ring)
  by_contra! hv
  have hle := hg.anti hp hu (by linarith [h1.pair,h2.pair])
  have hh := hg.strict_after hu (show q+(z-y) ∈ Icc (0:ℝ) 1 from
    ⟨by linarith [hq.1],by linarith [hy.2]⟩) h1.lt hv (by linarith [h1.widths])
  linarith [h1.widths,h2.widths]

end Wang.Strip
