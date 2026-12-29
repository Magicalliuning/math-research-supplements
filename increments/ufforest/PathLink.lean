import Nineteen

namespace ForestWords
variable {V : Type} {m : V} {w l : List (Edge V)} {e : Edge V}

def misses (m : V) (w : List (Edge V)) : Prop := inside {x | x ≠ m} w
def leg (e : Edge V) (m : V) : List (Edge V) := [(e.1,m),(m,e.2)]

lemma misses.cons {e : Edge V} (hw : misses m w) (x : e.1 ≠ m) (y : e.2 ≠ m) :
    misses m (e::w) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|k
  · exact ⟨x,y⟩
  · exact hw _ k

lemma misses.leg {j : V} {e : Edge V} (hw : misses m w)
    (x : e.1 ≠ m) (y : e.2 ≠ m) (h : j ≠ m) :
    misses m (ForestWords.leg e j ++ w) :=
  (hw.cons (e := (j,e.2)) h y).cons (e := (e.1,j)) x h

lemma localEq.semantic {A : Set V} {R S : Reln V}
    (er : Equivalence R) (es : Equivalence S) (h : localEq A R S)
    (hl : inside A l) (hw : inside A w) : score R l w = score S l w := by
  induction w generalizing R S with
  | nil => exact h.scoreOn hl
  | cons e w ih =>
    have he := hw e (by simp)
    have rest : inside A w := fun j hj => hw j (List.mem_cons_of_mem _ hj)
    rw [force_first er,force_first es]
    by_cases r : R e.1 e.2
    · rw [if_pos r,if_pos ((h _ he.1 _ he.2).mp r)]
    · rw [if_neg r,if_neg (mt ((h _ he.1 _ he.2).mpr) r)]
      exact ih (glue_equiv er e) (glue_equiv es e) (h.glueOn he) rest

theorem onePath (hl : misses m l) (hw : misses m w)
    (x : e.1 ≠ m) (y : e.2 ≠ m) (ne : e.1 ≠ e.2) :
    score Eq (leg e m ++ l) w = 3 * score Eq l w + score Eq l (e::w) := by
  let a : Edge V := (e.1,m)
  let b : Edge V := (m,e.2)
  let A := {z : V | z ≠ m}
  have ha : localEq A (glue Eq a) Eq := by
    intro u hu v hv
    change u ≠ m at hu
    change v ≠ m at hv
    simp [glue,a,hu,Ne.symm hv]
  have hb : localEq A (glue Eq b) Eq := by
    intro u hu v hv
    change u ≠ m at hu
    change v ≠ m at hv
    simp [glue,b,hu,Ne.symm hv]
  have hc : localEq A (glue (glue Eq a) b) (glue Eq e) := by
    intro u hu v hv
    change u ≠ m at hu
    change v ≠ m at hv
    simp [glue,a,b,hu,Ne.symm hv,x,x.symm,y,y.symm,ne,ne.symm]
  have move1 : score Eq l (a::w) = score Eq l w := by
    rw [force_first eqEquiv,if_neg (show a.1 ≠ a.2 from x)]
    exact ha.semantic (glue_equiv eqEquiv _) eqEquiv hl hw
  have move2 : score Eq l (b::w) = score Eq l w := by
    rw [force_first eqEquiv,if_neg (show b.1 ≠ b.2 from y.symm)]
    exact hb.semantic (glue_equiv eqEquiv _) eqEquiv hl hw
  have move3 : score Eq l (a::b::w) = score Eq l (e::w) := by
    have u : ¬glue Eq a b.1 b.2 := by simp [glue,a,b,x.symm,y.symm,ne]
    rw [force_first eqEquiv,if_neg (show a.1 ≠ a.2 from x),
      force_first (glue_equiv eqEquiv a),if_neg u,force_first eqEquiv,if_neg ne]
    exact hc.semantic (glue_equiv (glue_equiv eqEquiv _) _) (glue_equiv eqEquiv _) hl hw
  change score Eq (a::b::l) w = _
  rw [optional eqEquiv,optional eqEquiv,optional eqEquiv l b (a::w),
    score_perm eqEquiv l (List.Perm.swap a b w),move1,move2,move3]
  omega

theorem repeated (e : Edge V) (l w : List (Edge V)) :
    score Eq l (e::e::w) = 0 := by
  rw [force_first eqEquiv,force_first (glue_equiv eqEquiv _)]
  rw [if_pos (show glue Eq e e.1 e.2 from Or.inr (Or.inl ⟨rfl,rfl⟩))]
  simp

end ForestWords
