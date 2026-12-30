import WordRealize
namespace ForestStability
open SimpleGraph ForestWords ForestWords.Four
variable {V : Type} [Fintype V]

lemma classical_bound (h : AllForests) (l : List (Edge V)) (e f : Edge V)
    (cl : clean (e::f::l)) :
    score Eq l [] * score Eq l [e,f] ≤ score Eq l [e] * score Eq l [f] := by
  let G := fromEdgeSet (ForestWords.edgeSet (e::f::l))
  have eq : G.edgeSet = insert (lab e) (insert (lab f) (ForestWords.edgeSet l)) := by
    rw [show G.edgeSet = _ from realSet _ cl]
    exact (headEdge _ _).trans (congrArg (insert (lab e)) (headEdge _ _))
  have he : lab e ∈ G.edgeSet := by rw [eq]; simp
  have hf : lab f ∈ G.edgeSet := by rw [eq]; simp
  have dups : (lab e :: lab f :: l.map lab).Nodup := cl.2
  simp only [List.nodup_cons,List.mem_cons,not_or] at dups
  have ne := dups.1.1
  have em : lab e ∉ ForestWords.edgeSet l := dups.1.2
  have fm : lab f ∉ ForestWords.edgeSet l := dups.2.1
  have back : ForestWords.edgeSet l = G.edgeSet \ {lab e,lab f} := by
    rw [eq]
    ext x
    by_cases a : x = lab e
    · simp [a,em]
    by_cases b : x = lab f
    · simp [b,fm]
    simp [a,b]
  have sign := (graphSign_iff G _ _ he hf ne).mp (h V G _ _ he hf ne)
  have c0 : clean l := ⟨fun a ha => cl.1 _ (by simp [ha]),dups.2.2⟩
  have ce : clean (e::l) := by
    refine ⟨?_,List.nodup_cons.mpr ⟨dups.1.2,dups.2.2⟩⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|k
    · exact cl.1 _ (by simp)
    · exact c0.1 _ k
  have cf : clean (f::l) := ⟨fun _ ha => cl.1 _ (List.mem_cons_of_mem _ ha),
    List.nodup_cons.mpr dups.2⟩
  have h0 : ForestWords.edgeSet ([] : List (Edge V)) = ∅ := by ext; simp [ForestWords.edgeSet]
  have h1 (x : Edge V) : ForestWords.edgeSet [x] = {lab x} := by
    ext; simp [ForestWords.edgeSet]
  rw [simpleScore l [] c0,simpleScore l [e,f] cl,simpleScore l [e] ce,simpleScore l [f] cf,
    headEdge e [f],h1,h1,h0,back]
  dsimp only at sign
  exact_mod_cast sign

lemma list_bound (h : AllForests) (l : List (Edge V)) (e f : Edge V)
    (nl : proper l) (cl : clean [e,f]) :
    score Eq l [] * score Eq l [e,f] ≤ score Eq l [e] * score Eq l [f] := by
  let b := l.length
  have cb : clean ([e,f] ++ []) := by simpa using cl
  have k := wireCleanWith [e,f] [] l (b := b) le_rfl cb nl
  have bound := classical_bound h (wire b [] l) (send liftV e) (send liftV f) k
  change score Eq (wire b [] l) (liftL b []) * score Eq (wire b [] l) (liftL b [e,f]) ≤
    score Eq (wire b [] l) (liftL b [e]) * score Eq (wire b [] l) (liftL b [f]) at bound
  simp only [wireScore [] l _ nl (show l.length ≤ b from le_rfl),List.append_nil] at bound
  rw [mul_mul_mul_comm,mul_mul_mul_comm (27^l.length) (score Eq l [e])] at bound
  exact le_of_mul_le_mul_left bound (by positivity)

theorem reverse (h : AllForests) : ShieldSign := by
  intro W _ _ _ w nw a b i j ab ai aj bi bj ij _ _ _ _ _ _
  obtain ⟨l,nl,agree⟩ := realize w nw
  let e : Edge W := (a,b)
  let f : Edge W := (i,j)
  have ne : lab e ≠ lab f := by simp [lab,e,f,ai,aj]
  have cl : clean [e,f] := by
    constructor
    · intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · exact ab
      · exact ij
    · simpa using ne
  have ce : clean [e] := by simp [clean,e,ab]
  have cf : clean [f] := by simp [clean,f,ij]
  have c0 : clean ([] : List (Edge W)) := by simp [clean]
  have hs := list_bound h l e f nl cl
  have cv (q : List (Edge W)) (hc : clean q) :
      (score Eq l q : ℝ) = wZ w (ForestWords.edgeSet q) :=
    (labelled_sum l nl q hc).trans (weight_agree agree _)
  have k : (score Eq l [] : ℝ)*score Eq l [e,f] ≤ (score Eq l [e] : ℝ)*score Eq l [f] := by
    exact_mod_cast hs
  rw [cv _ c0,cv _ cl,cv _ ce,cv _ cf] at k
  have z : ForestWords.edgeSet ([] : List (Edge W)) = ∅ := by ext; simp [ForestWords.edgeSet]
  have u (x : Edge W) : ForestWords.edgeSet [x] = {lab x} := by ext; simp [ForestWords.edgeSet]
  rw [headEdge e [f],u,u,z] at k
  exact sub_nonneg.mpr k

theorem forward (h : ShieldSign) : AllForests := by
  intro W _ G e f he hf ne
  apply (graphSign_iff G _ _ he hf ne).mpr
  by_cases cross : ∃ x ∈ e, ∃ y ∈ f, (fromEdgeSet (∅ : Set (Sym2 W))).Reachable x y
  · have t := ForestRoots.pinned G ∅ (G.edgeSet \ {e,f}) e f (Set.empty_disjoint _) he hf ne
      (by simp) (by simp) cross
    dsimp only at t
    rw [show insert e (∅ : Set (Sym2 W)) = {e} by ext; simp,
        show insert f (∅ : Set (Sym2 W)) = {f} by ext; simp] at t
    exact t
  let C := G.edgeSet \ {e,f}
  have ce : e ∉ C := by simp [C]
  have cf : f ∉ C := by simp [C]
  have emp (x : Sym2 W) : insert x (∅ : Set (Sym2 W)) = {x} := by ext; simp
  let z := fun Q : Set (Sym2 W) => ((ForestWords.live Q C).ncard : ℤ)
  change z ∅ * z {e,f} ≤ z {e} * z {f}
  rcases (show 0 ≤ z {e,f} from Int.natCast_nonneg _).eq_or_lt with ht|ht
  · rw [← ht,mul_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have a := pinned_disjoint h W G ∅ C e f
    ⟨Set.empty_subset _,Set.sdiff_subset,Set.empty_disjoint _,he,hf,ne,by simp,by simp,ce,cf⟩ cross
  dsimp only at a
  rw [emp f,emp e] at a
  exact a ht

theorem forest_iff : AllForests ↔ ShieldSign := ⟨reverse,forward⟩
end ForestStability
