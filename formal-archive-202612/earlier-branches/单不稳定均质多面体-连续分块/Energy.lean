import Book
namespace Block
noncomputable section

variable {x : Input}

def Good (x : Input) (p : Pack) := ∃ y, Valid x 2 p y ∧ 0 ≤ y

theorem weights {l : List Pack} {r : List ℝ} (h : List.Forall₂ (Valid x 1) l r)
    (gs : List Pack) (rs : List Rows) (hg : ∀ g ∈ gs, Good x g) :
    ∃ w, Valid x 4 (weighted l gs rs) w ∧ 0 ≤ w := by
  induction gs generalizing rs with
  | nil => cases rs <;> exact ⟨_,(con 0).weak _,by simp⟩
  | cons g gs ih =>
    cases rs with
    | nil => exact ⟨_,(con 0).weak _,by simp⟩
    | cons a rs =>
      obtain ⟨w,hw,pw⟩ := ih rs fun y hy => hg y (List.mem_cons_of_mem _ hy)
      obtain ⟨v,hv,pv⟩ := hg g (by simp)
      obtain ⟨u,hu,pu⟩ := square_sum a h
      exact ⟨_,(hv.times hu).plus hw,add_nonneg (mul_nonneg pv pu) pw⟩

variable {a b u v w t : Pack} {A B' U V Y X : ℝ}

theorem nonnegEnergy (rs : Gram)
    (ha : Valid x 1 a A) (hb : Valid x 1 b B') (hu : Valid x 1 u U)
    (hv : Valid x 1 v V) (hw : Valid x 1 w Y)
    (gs : List Pack) (hg : ∀ g ∈ gs, Good x g) :
    ∃ z, Valid x 4 (energy a b u v w gs rs) z ∧ 0 ≤ z := by
  have h : List.Forall₂ (Valid x 1) [C 1,a,b,u,v,w] [1,A,B',U,V,Y] :=
    .cons (by simpa using (con 1).weak 1) (.cons ha (.cons hb (.cons hu (.cons hv (.cons hw .nil)))))
  obtain ⟨e,he,pe⟩ := weights h gs rs.parts hg
  obtain ⟨f,hf,pf⟩ := square_sum rs.free (bases 2 h)
  exact ⟨_,(scale 3000 hf).plus he,add_nonneg (mul_nonneg (by norm_num) pf) pe⟩

structure Side (k i : ℕ) (a b u v X : ℝ) : Prop where
  unitA : a*a+b*b ≤ 1
  unitB : u*u+v*v ≤ 1
  area : 0 ≤ a*v-b*u
  fan : 0 ≤ a*v-b*u+v-b
  left : i < k → u*u+v*v ≤ a*u+b*v
  right : k < i → a*a+b*b ≤ a*u+b*v
  close : i = k → a*u+b*v ≤ u*u+v*v ∧ a*u+b*v ≤ a*a+b*b ∧ 0 ≤ 3*(a*v-b*u)-v+b
  lower : 1/3 ≤ X
  upper : X ≤ 2

theorem factor {p : Pack} {s : ℝ} (h : Valid x 2 p s) (hs : 0 ≤ s) :
    Good x (C 3000*p) := ⟨_,scale 3000 h,mul_nonneg (by norm_num) hs⟩

theorem prices {k i : ℕ}
    (ha : Valid x 1 a A) (hb : Valid x 1 b B') (hu : Valid x 1 u U)
    (hv : Valid x 1 v V) (ht : Valid x 1 t (1000*X)) (h : Side k i A B' U V X) :
    ∀ g ∈ pay b v (a*a+b*b) (u*u+v*v) (a*u+b*v) (a*v-b*u) t i k, Good x g := by
  have d := (ha.times hv).minus (hb.times hu)
  have aa := (ha.times ha).plus (hb.times hb)
  have bb := (hu.times hu).plus (hv.times hv)
  have bu := (ha.times hu).plus (hb.times hv)
  have s := hb.up (by decide : 1≤2)
  have r := hv.up (by decide : 1≤2)
  have zero : Good x (C 3000*C 0) := factor ((con 0).weak _) (by simp)
  intro g hg
  simp only [pay,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with h₁|h₁|h₁|h₁|h₁|h₁|h₁|h₁|h₁ <;> subst g
  · exact factor d h.area
  · exact factor ((d.plus r).minus s) h.fan
  · split
    · exact factor (bu.minus bb) (sub_nonneg.mpr (h.left ‹_›))
    split
    · exact factor (bu.minus aa) (sub_nonneg.mpr (h.right ‹_›))
    exact factor (bb.minus bu) (sub_nonneg.mpr (h.close (by omega)).1)
  · split
    · exact factor (aa.minus bu) (sub_nonneg.mpr (h.close ‹_›).2.1)
    exact zero
  · split
    · exact factor (((scale 3 d).minus r).plus s) (by simpa using (h.close ‹_›).2.2)
    exact zero
  · exact factor (((con 1).weak _).minus aa) (by simpa using sub_nonneg.mpr h.unitA)
  · exact factor (((con 1).weak _).minus bb) (by simpa using sub_nonneg.mpr h.unitB)
  · exact ⟨_,((scale 3 ht).minus ((con 1000).weak _)).up (by decide : 1≤2),
      by norm_num;linarith only [h.lower]⟩
  · exact ⟨_,(((con 6000).weak _).minus (scale 3 ht)).up (by decide : 1≤2),
      by norm_num;linarith only [h.upper]⟩

end
end Block
