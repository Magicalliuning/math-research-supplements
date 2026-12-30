import Grid

/-!
# A finite test for equality of the marked slack under every four-terminal extension

Liuning Peng, developed with OpenAI Codex (GPT-6).
The contacts in the tests have independent edge labels. The grids use
multiplicities 0, 1, 2 for each member of a matching of cross edges.
-/

namespace ForestWords.Four
variable {V : Type}

lemma timesEq (p : Port → V) (l : List (Edge V)) (i : Contact) (n : ℕ) :
    times i n (signature p l) = signature p (List.replicate n (send p (point i)) ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,addSignature,← ih]
    exact Function.iterate_succ_apply' _ _ _

lemma gridEq (p : Port → V) (l : List (Edge V)) (i j : Contact) (m n : ℕ) :
    times i m (times j n (signature p l)) = times j n (times i m (signature p l)) := by
  rw [timesEq,timesEq,timesEq,timesEq,← List.append_assoc,← List.append_assoc]
  funext u
  unfold signature vec
  rw [perm_optional eqEquiv _ (List.Perm.append_right l List.perm_append_comm)]

lemma gridFlip {p : Port → V} {l k : List (Edge V)} {i j : Contact}
    (h : grid (signature p l) (signature p k) i j) :
    grid (signature p l) (signature p k) j i := by
  intro n hn m hm
  rw [gridEq p l j i,gridEq p k j i]
  exact h m hm n hn

/-- Two grids sharing their origin and two adjacent-pair tests, 19 in all. -/
def panel (x y : Vec) :=
  grid x y 1 4 ∧ grid x y 2 3 ∧
  defect (add 2 (add 1 x)) = defect (add 2 (add 1 y)) ∧
  defect (add 3 (add 1 x)) = defect (add 3 (add 1 y))

lemma mixedEq {x y : Vec} {i j : Contact} (hi : line x y i) (hj : line x y j)
    (k : defect (add j (add i x)) = defect (add j (add i y))) :
    mixed x i j = mixed y i j := by
  unfold mixed
  rw [k,line1 hi,line1 hj,line0 hi]

lemma panelToProbes (p : Port → V) (l k : List (Edge V))
    (h : panel (signature p l) (signature p k)) :
    probes (signature p l) = probes (signature p k) := by
  obtain ⟨xw,yz,xy,xz⟩ := h
  have x := gridRow xw
  have y := gridRow yz
  have z := gridRow (gridFlip yz)
  have w := gridRow (gridFlip xw)
  have h0 : probe2 (signature p l) 1 4 = probe2 (signature p k) 1 4 :=
    lineForced (gridForced p l k 1 4 xw)
  have h11 : first (signature p l) 1 = first (signature p k) 1 := by
    unfold first
    rw [line1 x,line0 x,lineForced x]
  unfold probes
  rw [h0,gridHigh p l k 1 4 xw,gridHigh p l k 4 1 (gridFlip xw),
    gridHigh p l k 2 3 yz,gridHigh p l k 3 2 (gridFlip yz),
    lineForced x,lineForced y,lineForced z,lineForced w,mixedEq x y xy,mixedEq x z xz,h11]

def exteriorEqual (p : Port → V) (l k : List (Edge V)) :=
  ∀ (A B : Set V) (t : List (Edge V)),
    (∀ i, p i ∈ A) → (∀ i, p i ∈ B) →
    (∀ x ∈ A, x ∈ B → ∃ i, p i = x) →
    inside A l → inside A k → inside B t →
    defect (signature p (l ++ t)) = defect (signature p (k ++ t))

lemma extToPanel (p : Port → V) (l k : List (Edge V)) (hx : exteriorEqual p l k) :
    panel (signature p l) (signature p k) := by
  have h (t : List (Edge V)) (ht : inside (Set.range p) t) :
      defect (signature p (t ++ l)) = defect (signature p (t ++ k)) := by
    have eq := hx Set.univ (Set.range p) t (fun _ => trivial) (fun i => ⟨i,rfl⟩)
      (fun _ _ r => r) (fun _ _ => ⟨trivial,trivial⟩) (fun _ _ => ⟨trivial,trivial⟩) ht
    have swap (u : List (Edge V)) : signature p (u ++ t) = signature p (t ++ u) := by
      funext i
      unfold signature vec
      rw [perm_optional eqEquiv _ (show (u ++ t).Perm (t ++ u) from List.perm_append_comm)]
    rwa [swap l,swap k] at eq
  have g (i j : Contact) : grid (signature p l) (signature p k) i j := by
    intro n _ m _
    rw [timesEq,timesEq,timesEq,timesEq,← List.append_assoc,← List.append_assoc]
    apply h
    intro e he
    rcases List.mem_append.mp he with hi|hj
    · obtain rfl := (List.mem_replicate.mp hi).2
      exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · obtain rfl := (List.mem_replicate.mp hj).2
      exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  exact ⟨g 1 4,g 2 3,g 2 1 1 (by decide) 1 (by decide),g 3 1 1 (by decide) 1 (by decide)⟩

theorem panel_iff {p : Port → V} (inj : Function.Injective p) (l k : List (Edge V)) :
    panel (signature p l) (signature p k) ↔ exteriorEqual p l k :=
  ⟨fun h _ _ _ left right inter hl hk ht =>
    contextFromTests inj left right inter hl hk ht (panelToProbes p l k h),extToPanel _ _ _⟩

theorem compact_iff {p : Port → V} (inj : Function.Injective p) (l k : List (Edge V)) :
    compact (signature p l) = compact (signature p k) ↔ exteriorEqual p l k :=
  ⟨fun h _ _ _ left right inter hl hk ht => context inj left right inter hl hk ht h,
    fun h => recoverCompact (topPositive inj _) (topPositive inj _)
      (panelToProbes p l k (extToPanel p l k h))⟩

end ForestWords.Four
