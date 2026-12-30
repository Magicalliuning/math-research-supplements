import ModelLower
import ModelData

noncomputable section
namespace V13.NineModel
open Tet Relax

theorem mirrorHull (i : Fin 9) : mirror g.vec (pts i) ∈ hull pts := by
  fin_cases i
  · exact mirrored (v:=vertices) g 0 4 5 6 7 7 47 60 60 (by decide +kernel)
  · exact mirrored (v:=vertices) g 1 5 6 7 8 84 377 377 341 (by decide +kernel)
  · exact mirrored (v:=vertices) g 2 5 6 7 8 735 253 253 1117 (by decide +kernel)
  · exact mirrored (v:=vertices) g 3 4 6 7 8 595 118 118 1125 (by decide +kernel)
  · exact mirrored (v:=vertices) g 4 2 6 7 8 276 148 148 589 (by decide +kernel)
  · exact mirrored (v:=vertices) g 5 0 5 6 7 2000 109 1914 1914 (by decide +kernel)
  · exact mirrored (v:=vertices) g 6 1 6 7 8 624 47 650 488 (by decide +kernel)
  · exact mirrored (v:=vertices) g 7 1 6 7 8 624 650 47 488 (by decide +kernel)
  · exact mirrored (v:=vertices) g 8 1 4 6 7 479 230 475 475 (by decide +kernel)

theorem inside : g.vec ∈ interior (hull pts) := insideMirror shape mirrorHull

theorem strictAt {d : ℤ} {m : P} (o : E) (hd : 0 < d)
    (eq : m.vec = (d:ℝ) • o) (inn : o ∈ interior (hull pts)) (i : Fin 9)
    (scores : ∀ j, j ≠ i → score vertices d m i j < 0) :
    unstable (hull pts) o (pts i) := by
  apply (boundaryIff (Set.finite_range pts) inn).mpr
  refine ⟨Set.mem_range_self i,?_⟩
  rintro _ ⟨j,rfl⟩ ne
  have q := scores j (fun e => ne (congrArg pts e))
  have neg : (score vertices d m i j : ℝ) < 0 := by exact_mod_cast q
  rw [scoreSound o eq] at neg
  exact neg_of_mul_neg_right neg (show 0 ≤ (d:ℝ) by exact_mod_cast hd.le)

theorem allActual (i : Fin 9) : unstable (hull pts) (centroid (hull pts)) (pts i) := by
  have negative : ∀ i j, j ≠ i → score vertices D M i j < 0 := by decide +kernel
  exact strictAt _ (by decide) centroidEq shape.body.inside i (negative i)

theorem single : ∃! x, unstable (hull pts) g.vec x := by
  have eq : g.vec = ((1:ℤ):ℝ) • g.vec := by simp
  refine ⟨pts 0,strictAt g.vec (by decide) eq inside 0 (by decide +kernel),?_⟩
  intro x hx
  have t := (boundaryIff (Set.finite_range pts) inside).mp hx
  obtain ⟨i,rfl⟩ := t.1
  by_cases e : i = 0
  · exact congrArg pts e
  have steps : ∀ j, j ≠ 0 → parent j ≠ j ∧ 0 < score vertices 1 g j (parent j) := by
    decide +kernel
  obtain ⟨ne,pos⟩ := steps i e
  have pp : (0:ℝ) < score vertices 1 g i (parent i) := by exact_mod_cast pos
  rw [scoreSound g.vec eq,Int.cast_one,one_mul] at pp
  exact ((t.2 _ (Set.mem_range_self (parent i)) (shape.inj.ne ne)).not_ge pp.le).elim

structure Three where
  i : Fin 9
  j : Fin 9
  k : Fin 9

abbrev eligible (r : Fin 9) (t : Three) :=
  t.i < t.j ∧ t.j < t.k ∧ t.i ≠ r ∧ t.j ≠ r ∧ t.k ≠ r

def residual (r : Fin 9) (t : Three) :=
  ((((vertices r).plus (vertices t.i)).plus (vertices t.j)).plus (vertices t.k)).minus (g.times 4)

abbrev good (r : Fin 9) (a b c d : Three) (i j k l : ℤ) :=
  eligible r a ∧ eligible r b ∧ eligible r c ∧ eligible r d ∧
  0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧
    ((((residual r a).times i).plus ((residual r b).times j)).plus
      ((residual r c).times k)).plus ((residual r d).times l) = P.origin

theorem certificate (r : Fin 9) : ∃ a b c d i j k l, good r a b c d i j k l := by
  fin_cases r
  · exact ⟨⟨1,5,6⟩,⟨1,5,7⟩,⟨4,5,6⟩,⟨5,6,7⟩,8,25,17,2162,by decide +kernel⟩
  · exact ⟨⟨0,6,7⟩,⟨5,6,7⟩,⟨6,7,8⟩,⟨0,6,7⟩,2,50,278,2,by decide +kernel⟩
  · exact ⟨⟨0,6,7⟩,⟨0,6,8⟩,⟨0,7,8⟩,⟨6,7,8⟩,232,619,619,6768,by decide +kernel⟩
  · exact ⟨⟨0,6,7⟩,⟨0,6,8⟩,⟨0,7,8⟩,⟨6,7,8⟩,1348,1111,1111,4668,by decide +kernel⟩
  · exact ⟨⟨0,6,7⟩,⟨0,6,8⟩,⟨0,7,8⟩,⟨6,7,8⟩,2194,421,421,1083,by decide +kernel⟩
  · exact ⟨⟨0,1,7⟩,⟨0,1,8⟩,⟨0,4,6⟩,⟨0,6,7⟩,13,2,13,1096,by decide +kernel⟩
  · exact ⟨⟨0,1,7⟩,⟨0,4,7⟩,⟨0,5,7⟩,⟨0,1,7⟩,6,38,1018,6,by decide +kernel⟩
  · exact ⟨⟨0,1,6⟩,⟨0,4,6⟩,⟨0,5,6⟩,⟨0,1,6⟩,6,38,1018,6,by decide +kernel⟩
  · exact ⟨⟨0,6,7⟩,⟨1,5,6⟩,⟨1,5,7⟩,⟨5,6,7⟩,398,2721,2721,717,by decide +kernel⟩

theorem allTriples (u : E) (r : Fin 9) :
    ∃ t, eligible r t ∧ inner ℝ u (residual r t).vec ≤ 0 := by
  obtain ⟨a,b,c,d,i,j,k,l,p,q,s,t,hi,hj,hk,hl,e⟩ := certificate r
  by_contra! no
  have eq := congrArg (fun x : P => inner ℝ u x.vec) e
  simp only [P.plus_vec,P.times_vec,inner_add_right,real_inner_smul_right,P.vec_origin,
    inner_zero_right] at eq
  have x := mul_pos (show (0:ℝ) < i by exact_mod_cast hi) (no a p)
  have y := mul_pos (show (0:ℝ) < j by exact_mod_cast hj) (no b q)
  have z := mul_pos (show (0:ℝ) < k by exact_mod_cast hk) (no c s)
  have w := mul_pos (show (0:ℝ) < l by exact_mod_cast hl) (no d t)
  linarith only [x,y,z,w,eq]

theorem sortedThree {ι : Type} (f : ι → ℝ) (h : ℝ) (a b c : ι)
    (d : a ≠ b) (e : a ≠ c) (g : b ≠ c)
    (low : h+f a+f b+f c ≤ 0) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    f i ≤ f j ∧ f j ≤ f k ∧ h+f i+f j+f k ≤ 0 := by
  rcases le_total (f a) (f b) with ab|ba
  · rcases le_total (f b) (f c) with bc|cb
    · exact ⟨a,b,c,d,e,g,ab,bc,low⟩
    rcases le_total (f a) (f c) with ac|ca
    · exact ⟨a,c,b,e,d,g.symm,ac,cb,by linarith⟩
    · exact ⟨c,a,b,e.symm,g.symm,d,ca,ab,by linarith⟩
  · rcases le_total (f a) (f c) with ac|ca
    · exact ⟨b,a,c,d.symm,g,e,ba,ac,by linarith⟩
    rcases le_total (f b) (f c) with bc|cb
    · exact ⟨b,c,a,g,d.symm,e.symm,bc,ca,by linarith⟩
    · exact ⟨c,b,a,g.symm,e.symm,d.symm,cb,ba,by linarith⟩

theorem allDirs : Weight.triLimits pts g.vec := by
  intro u r
  obtain ⟨t,⟨a,b,_⟩,q⟩ := allTriples u r
  apply sortedThree (fun i => inner ℝ u (pts i-g.vec))
    (inner ℝ u (pts r-g.vec)) t.i t.j t.k a.ne (a.trans b).ne b.ne
  simp only [residual,P.plus_vec,P.minus_vec,P.times_vec,inner_sub_right,inner_add_right,
    real_inner_smul_right,Int.cast_ofNat] at q
  simp only [pts,labels,inner_sub_right]
  linarith only [q]

theorem triSharp : IsLeast {n | triModel n} 9 :=
  ⟨⟨pts,g.vec,shape,inside,allDirs,single⟩,fun _ h => pairLower (triToPair h)⟩

theorem pairSharp : IsLeast {n | pairModel n} 9 :=
  ⟨triToPair triSharp.1,fun _ h => pairLower h⟩

theorem gap : ∃ (v : Fin 9 → E) (o : E), Shape v ∧ o ∈ interior (hull v) ∧
    Weight.triLimits v o ∧ (∃! x, unstable (hull v) o x) ∧
    (∀ i, unstable (hull v) (centroid (hull v)) (v i)) :=
  ⟨pts,g.vec,shape,inside,allDirs,single,allActual⟩

end V13.NineModel
