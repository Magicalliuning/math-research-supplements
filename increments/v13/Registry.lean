import Dual
import Height
import Positions

open Set
noncomputable section
namespace V13.Registry

abbrev I (m : ℕ) := Fin (m+1)
abbrev Word (m : ℕ) := I m → I m

def reject {m : ℕ} (p : Word m) :=
  ∀ (v : Fin 9 → E), Shape v → ∀ l : I m → Fin 9, Function.Injective l →
    monoAt (hull v) (v (l 0)) → (∀ i, edge v (l (p i)) (l i)) → False

variable {n : ℕ}

def grow (p : Word n) (a : I n) : Word (n+1) :=
  Fin.snoc (α:=fun _ => I (n+1)) (fun i => (p i).castSucc) a.castSucc

def matchesTree (p q e : Word n) :=
  e 0 = 0 ∧ (∀ i j, e i = e j → i = j) ∧ ∀ i, e (q i) = p (e i)

theorem transfer {p q : Word n} (e : Word n)
    (verify : e 0 = 0 ∧ (∀ i j, e i = e j → i = j) ∧ ∀ i, e (q i) = p (e i))
    (no : reject q) : reject p := by
  intro v h l inj mono arrows
  have ie : Function.Injective e := fun i j => verify.2.1 i j
  exact no v h (l ∘ e) (inj.comp ie) (by simpa [verify.1] using mono)
    (fun i => by simp only [Function.comp_apply,verify.2.2]; exact arrows _)

theorem step (p : Word n) (lt : n < 8) (all : ∀ a, reject (grow p a)) :
    reject p := by
  classical
  intro v h l inj mono arrows
  let R := range l
  let T := Finset.univ.filter fun j => j ∉ R
  have ne : T.Nonempty := by
    by_contra! empty
    have onto : Function.Surjective l := by
      intro j
      by_contra missing
      have mem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,missing⟩
      simp [empty] at mem
    have sz := Fintype.card_le_of_surjective l onto
    simp only [I,Fintype.card_fin] at sz
    omega
  obtain ⟨j,mem,top⟩ := T.exists_max_image (fun i => ‖V v i‖^2) ne
  have out : j ∉ R := (Finset.mem_filter.mp mem).2
  have diff : j ≠ l 0 := fun e => out ⟨0,e.symm⟩
  obtain ⟨u,worksU⟩ := works_of_mono h mono
  obtain ⟨nq,ar⟩ := worksU j diff
  have q := (arrow_iff h _ _).mp ar
  have up : ‖V v j‖^2 < ‖V v (u j)‖^2 := rise (h.inj.ne nq) q
  have placed : u j ∈ R := by
    by_contra miss
    exact up.not_ge (top _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,miss⟩))
  obtain ⟨a,ea⟩ := placed
  let L := Fin.snoc (α:=fun _ => Fin 9) l j
  have last : L (Fin.last (n+1)) = j := Fin.snoc_last _ _
  have old (i : I n) : L i.castSucc = l i := Fin.snoc_castSucc _ _ _
  have il : Function.Injective L := by
    intro i k e
    induction i using Fin.lastCases <;> induction k using Fin.lastCases
    · rfl
    · rename_i b
      rw [last,old] at e; exact (out ⟨b,e.symm⟩).elim
    · rename_i b
      rw [last,old] at e; exact (out ⟨b,e⟩).elim
    · rw [old,old] at e
      exact congrArg Fin.castSucc (inj e)
  have root : L 0 = l 0 := old 0
  refine all a v h L il (by rw [root];exact mono) ?_
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [grow,Fin.snoc_last,last,old,ea]
    exact (step_iff _ _ _).mp q
  | cast i =>
    rw [grow,Fin.snoc_castSucc,old,old]
    exact arrows i

theorem finish (no : reject (m:=0) ![0]) : ¬attainable 9 := by
  rintro ⟨v,h,_,x,hx,uniq⟩
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hx).1
  have m : monoAt (hull v) (v r) := fun y => ⟨uniq y,by rintro rfl;exact hx⟩
  exact no v h (fun _ => r) (fun a b _ => Fin.ext (by omega)) m
    (fun _ => edge_self v _)

def bySteps (p : Word n) (r i : I n) : ℕ → Prop
  | 0 => i = r
  | k+1 => i = r ∨ bySteps p r (p i) k

instance (p : Word n) (r i : I n) (d : ℕ) : Decidable (bySteps p r i d) := by
  induction d generalizing i with
  | zero => rw [bySteps];infer_instance
  | succ d ih =>
    rw [bySteps]
    let : Decidable (bySteps p r (p i) d) := ih (p i)
    infer_instance

theorem reach {p : Word n} {v : Fin 9 → E} {l : I n → Fin 9}
    (arrows : ∀ i, edge v (l (p i)) (l i)) {a b : I n} {d : ℕ}
    (walk : bySteps p a b d) : within v (l a) (l b) d := by
  induction d generalizing b with
  | zero =>
    change b=a at walk
    subst b; rfl
  | succ d ih =>
    rw [bySteps] at walk
    rcases walk with e|path
    · subst b;exact (within.self _ _).pad (Nat.zero_le _)
    exact (ih path).join (within.one (arrows b))

theorem low (p : Word 8) (h : ∀ i, bySteps p 0 i 4) : reject p := by
  intro v shape l inj mono arrows
  obtain ⟨j,miss⟩ := nineDepth shape (by simp) mono
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  exact miss (reach arrows (h i))


theorem stepOne {p : Word n} {v : Fin 9 → E} {l : I n → Fin 9}
    (arrows : ∀ i, edge v (l (p i)) (l i)) {a b : I n}
    (walk : bySteps p a b 1) : edge v (l a) (l b) := by
  rw [bySteps,bySteps] at walk
  rcases walk with e|e
  · subst b;exact edge_self v _
  · rw [← e];exact arrows _

theorem small (p : Word 8) (a b : I 8)
    (test : bySteps p 0 a 1 ∧ bySteps p a b 1 ∧
      ∀ i, bySteps p 0 i 1 ∨ bySteps p a i 3 ∨ bySteps p b i 3) : reject p := by
  intro v h l inj m arr
  obtain ⟨j,x,y,z⟩ := escape133 h.body (rootNe h.body m)
    (stepOne arr test.1) (stepOne arr test.2.1)
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  rcases test.2.2 i with q|q|q
  · exact x (stepOne arr q)
  · exact y (reach arr q)
  · exact z (reach arr q)

theorem middle (p : Word 8) (r a b y : I 8)
    (test : bySteps p 0 r 1 ∧ bySteps p r a 1 ∧ bySteps p a b 1 ∧ bySteps p b y 3 ∧
      ∀ i, i ≠ y → i = 0 ∨ bySteps p r i 2 ∨ bySteps p b i 2) : reject p := by
  intro v h l inj m arr
  obtain ⟨u,t,w,z,s⟩ := test
  apply TwoStep.withPredecessor h (rootNe h.body m)
    (stepOne arr u) (stepOne arr t) (stepOne arr w) (l y) (reach arr z)
  intro j ne
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  rcases s i (fun q => ne (congrArg l q)) with q|q|q
  · exact .inl (congrArg l q)
  · exact .inr (.inl (reach arr q))
  · exact .inr (.inr (reach arr q))

def edgeTerms (p : Word 8) :=
  (List.finRange 8).map fun i =>
    (Gram.one i.succ,Gram.one i.succ-Gram.one (p i.succ))

theorem viaGram (p : Word 8) (no : Gram.rejected 0 (edgeTerms p)) : reject p := by
  intro v h l inj m arr
  let w := v ∘ l
  have range : Set.range w = Set.range v := by
    rw [show Set.range w = _ from Set.range_comp v l,
      (Finite.surjective_of_injective inj).range_eq,Set.image_univ]
  have eq : hull w = hull v := congrArg (convexHull ℝ) range
  have body : Body (hull w) := by rw [eq];exact h.body
  have shift (j) : Partition.centerLabel w j = V v (l j) := by
    unfold Partition.centerLabel;rw [eq];rfl
  have nz : Partition.centerLabel w 0 ≠ 0 := by
    rw [shift];exact sub_ne_zero.mpr (rootNe h.body m)
  apply no w body nz
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  simp only [Gram.signed,Gram.lin_one,Gram.lin_sub,inner_sub_right,real_inner_self_eq_norm_sq,shift]
  rw [real_inner_comm,sub_nonpos]
  exact arr _

end V13.Registry
