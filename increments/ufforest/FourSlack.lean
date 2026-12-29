import FourGlue
namespace ForestWords.Four
variable {V : Type} {p : Port → V} {l t : List (Edge V)} {A B : Set V}

def defect (x : Vec) : ℤ := x 1 * x 6 - x 0 * x 11

theorem productDefect (inj : Function.Injective p) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (ht : inside B t) :
    defect (product (signature p t) (signature p l)) = 16 * defect (signature p (t ++ l)) := by
  rw [productEq inj right inter hl ht]
  unfold defect
  ring

theorem determinant (p : Port → V) (l : List (Edge V)) :
    defect (signature p l) =
    (score Eq l [(p 0,p 1)] : ℤ) * score Eq l [(p 2,p 3)] -
      (score Eq l [] : ℤ) * score Eq l [(p 0,p 1),(p 2,p 3)] := by
  rfl

theorem realDefect [Fintype V] (p : Port → V) (l : List (Edge V))
    (cl : clean ([(p 0,p 1),(p 2,p 3)] ++ l)) :
    defect (signature p l) =
    ((live (edgeSet [(p 0,p 1)]) (edgeSet l)).ncard : ℤ) *
      (live (edgeSet [(p 2,p 3)]) (edgeSet l)).ncard -
    ((live (edgeSet []) (edgeSet l)).ncard : ℤ) *
      (live (edgeSet [(p 0,p 1),(p 2,p 3)]) (edgeSet l)).ncard := by
  have ok1 : clean ((p 0,p 1)::l) := by
    refine ⟨fun x hx => cl.1 x ?_,?_⟩
    · simp at hx ⊢; tauto
    · have k := cl.2
      simp only [List.cons_append,List.nil_append,List.map_cons,List.nodup_cons,List.mem_cons] at k ⊢
      tauto
  have ok2 : clean ((p 2,p 3)::l) := ⟨fun x hx => cl.1 x (List.mem_cons_of_mem _ hx),
    (List.nodup_cons.mp cl.2).2⟩
  have ok0 : clean l := ⟨fun x hx => ok2.1 x (List.mem_cons_of_mem _ hx),
    (List.nodup_cons.mp ok2.2).2⟩
  rw [determinant,simpleScore l [_] ok1,simpleScore l [_] ok2,simpleScore l [] ok0,
    simpleScore l _ cl]

end ForestWords.Four
