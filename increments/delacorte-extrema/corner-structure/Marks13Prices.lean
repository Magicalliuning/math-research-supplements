import Marks13Data
namespace DelacorteRadialBound.Pack.Marks13
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
def focus : Finset I := {119,167}
def inCorner (s : S) : Bool :=
  (s.1.val == 0 || s.1.val == 12) && (s.2.val == 0 || s.2.val == 12)
def premium (i : I) (s : S) : ℤ := if i ∈ focus ∧ inCorner s = false then 1916 else 0
theorem premium_same (i : I) (s : S) : premium i (FoldGrid.rep s) = premium i s := by
  have t : ∀ a : S, inCorner (FoldGrid.rep a) = inCorner a := by decide +kernel
  unfold premium;rw [t]
def reps : List S := [(0,0),(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(3,3),(0,4),(1,4),(2,4),(3,4),(4,4),(0,5),(1,5),(2,5),(3,5),(4,5),(5,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(6,6)]
theorem included : ∀ s : S, FoldGrid.rep s ∈ reps := by decide +kernel
theorem mirror : ∀ j : J, FoldGrid.mirrored (base j) := by
  unfold FoldGrid.mirrored;decide +kernel
theorem priceMirror : ∀ s, col (FoldGrid.rep s) = col s := by decide +kernel
noncomputable def test (i : I) := reps.all fun s =>
  decide (4 * (W i * R s + 4 * premium i s) ≤ row i + col s +
    ∑ j ∈ menu i, (base j).grant i s)
noncomputable def page (a : Fin 13) := (List.finRange 13).all fun u => test (finProdFinEquiv (a,u))
theorem lines0 : page 0 = true := by decide +kernel
theorem lines1 : page 1 = true := by decide +kernel
theorem lines2 : page 2 = true := by decide +kernel
theorem lines3 : page 3 = true := by decide +kernel
theorem lines4 : page 4 = true := by decide +kernel
theorem lines5 : page 5 = true := by decide +kernel
theorem lines6 : page 6 = true := by decide +kernel
theorem lines7 : page 7 = true := by decide +kernel
theorem lines8 : page 8 = true := by decide +kernel
theorem lines9 : page 9 = true := by decide +kernel
theorem lines10 : page 10 = true := by decide +kernel
theorem lines11 : page 11 = true := by decide +kernel
theorem lines12 : page 12 = true := by decide +kernel
theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=13) (n:=13)).surjective i
  have t : page a = true := by
    fin_cases a
    · exact lines0
    · exact lines1
    · exact lines2
    · exact lines3
    · exact lines4
    · exact lines5
    · exact lines6
    · exact lines7
    · exact lines8
    · exact lines9
    · exact lines10
    · exact lines11
    · exact lines12
  exact List.all_eq_true.mp t b (List.mem_finRange b)

theorem fit (i : I) (s : S) :
    4 * (weight 13 i * radius 13 s + 4 * premium i s) ≤
      row i + col s + ∑ j ∈ menu i, (base j).grant i s := by
  have h := List.all_eq_true.mp (allRows i) (FoldGrid.rep s) (included _)
  simp only [decide_eq_true_eq,wcheck,rcheck,FoldGrid.radial,priceMirror,premium_same] at h
  rw [sum_congr rfl (fun j _ => FoldGrid.grant (base j) (mirror j) i s)] at h
  exact h

theorem total : (∑ i, row i) + (∑ s, col s) + plan.margin < 4 * (4*((3217988:ℤ)+1)) := by
  decide +kernel
end DelacorteRadialBound.Pack.Marks13
#print axioms DelacorteRadialBound.Pack.Marks13.fit
#print axioms DelacorteRadialBound.Pack.Marks13.total
