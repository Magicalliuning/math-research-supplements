import BabaiSeressMarkedKernels

/-! # Prescribed three-cycles through nested systems of local kernels -/

namespace BabaiSeressNestedKernels

open Equiv Equiv.Perm Finset BabaiSeressMarkedKernels BabaiSeressDiameterTransfer
open scoped Classical commutatorElement

private def tri (i j k : Fin 5) (ij : i≠j) (jk : j≠k) : Mark :=
  ⟨swap i j*swap j k,by rw [mem_alternatingGroup,map_mul,sign_swap ij,sign_swap jk]; decide⟩

def cycle : Mark := tri 0 1 2 (by decide) (by decide)

theorem cycle_is_three : cycle.val.IsThreeCycle :=
  card_support_eq_three_iff.mp (by decide)

set_option maxRecDepth 8192 in
theorem split_cycle {a : Mark} (ca : IsConj cycle a) :
    ∃ p q : Mark, IsConj cycle p ∧ IsConj cycle q ∧ ⁅p,q⁆=a := by
  let u := tri 0 3 4 (by decide) (by decide)
  let v := tri 0 4 2 (by decide) (by decide)
  let p := tri 1 2 3 (by decide) (by decide)
  let q := tri 0 4 1 (by decide) (by decide)
  have up : u*cycle*u⁻¹=p := by apply Subtype.ext; ext1 i; fin_cases i <;> rfl
  have vq : v*cycle*v⁻¹=q := by apply Subtype.ext; ext1 i; fin_cases i <;> rfl
  have eq : ⁅p,q⁆=cycle := by apply Subtype.ext; ext1 i; fin_cases i <;> rfl
  obtain ⟨g,hg⟩ := isConj_iff.mp ca
  let f := (MulAut.conj g).toMonoidHom
  refine ⟨f p,f q,isConj_iff.mpr ⟨g*u,?_⟩,isConj_iff.mpr ⟨g*v,?_⟩,?_⟩
  · change (g*u)*cycle*(g*u)⁻¹=g*p*g⁻¹
    rw [← up]
    group
  · change (g*v)*cycle*(g*v)⁻¹=g*q*g⁻¹
    rw [← vq]
    group
  · rw [← map_commutatorElement,eq]
    exact hg

variable {H G : Type*} [Group H] [Group G] {S : Set G}

private theorem four_pow_bound {m : ℕ} (pos : 0 < m) : 4^(Nat.clog 2 m) ≤ m^3 := by
  by_cases small : m≤3
  · interval_cases m <;> decide
  have size : 2^(Nat.clog 2 m)≤2*m := by
    cases e : Nat.clog 2 m with
    | zero => simp; omega
    | succ j =>
      have prev := Nat.pow_lt_of_lt_clog (b := 2) (x := m) (y := j) (by omega)
      rw [pow_succ]; omega
  calc
    _ = (2^Nat.clog 2 m)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
    _ ≤ (2*m)^2 := Nat.pow_le_pow_left size 2
    _ = 4*m^2 := by ring
    _ ≤ m*m^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The marked output at each internal node is fixed in advance. No separate
conjugator is inserted when merging two normal kernels. -/
theorem intersect_prescribed (act : H →* G) (mark : H →* Mark) {m L : ℕ}
    (pos : 0 < m) (N : Fin m → Subgroup H) [∀ i, (N i).Normal]
    (each : ∀ i a, IsConj cycle a → ∃ w∈N i, mark w=a ∧ Short S L (act w))
    (a : Mark) (ca : IsConj cycle a) :
    ∃ w : H, (∀ i, w∈N i) ∧ mark w=a ∧ Short S (m^3*L) (act w) := by
  let idx (i : ℕ) : Fin m := ⟨min i (m-1),by omega⟩
  have tree (r j : ℕ) (b : Mark) (cb : IsConj cycle b) :
      ∃ w : H, (∀ i, j ≤ i → i < j+2^r → w∈N (idx i)) ∧ mark w=b ∧ Short S (4^r*L) (act w) := by
    induction r generalizing j b with
    | zero =>
      obtain ⟨w,wm,wb,wc⟩ := each (idx j) b cb
      exact ⟨w,fun i lo hi => (show i=j by simp at hi; omega) ▸ wm,wb,by simpa using wc⟩
    | succ r ih =>
      obtain ⟨p,q,cp,cq,target⟩ := split_cycle cb
      obtain ⟨u,left,up,uc⟩ := ih j p cp
      obtain ⟨w,right,wq,wc⟩ := ih (j+2^r) q cq
      refine ⟨⁅u,w⁆,fun i lo hi => ?_,by rw [map_commutatorElement,up,wq,target],?_⟩
      · by_cases lt : i < j+2^r
        · exact Subgroup.commutator_le_left (N (idx i)) ⊤
            (Subgroup.commutator_mem_commutator (left i lo lt) (Subgroup.mem_top _))
        · exact Subgroup.commutator_le_right ⊤ (N (idx i))
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (right i (by omega) (by rw [pow_succ] at hi; omega)))
      · rw [map_commutatorElement,commutatorElement_def]
        exact short_mono (le_of_eq (by ring))
          (short_mul (short_mul (short_mul uc wc) (short_inv uc)) (short_inv wc))
  obtain ⟨w,wm,wa,wc⟩ := tree (Nat.clog 2 m) 0 a ca
  refine ⟨w,fun i => ?_,wa,short_mono (Nat.mul_le_mul_right L (four_pow_bound pos)) wc⟩
  have atIndex := wm i.val (Nat.zero_le _) (by have := Nat.le_pow_clog (b := 2) (by decide) m; omega)
  exact (show idx i.val=i from Fin.ext (Nat.min_eq_left (by omega))) ▸ atIndex

/-- At each split, the intersection over a child is required to be normal
only in the subgroup available at that node. -/
inductive KernelTree (H : Type*) [Group H] : List ℕ → Type _ where
  | leaf (N : Subgroup H) : KernelTree H []
  | node {sizes : List ℕ} {m : ℕ} (pos : 0 < m) (children : Fin m → KernelTree H sizes) :
    KernelTree H (m::sizes)

def KernelTree.target : {sizes : List ℕ} → KernelTree H sizes → Subgroup H
  | _, .leaf N => N
  | _, .node _ children => ⨅ i, (children i).target

def KernelTree.readyWith (leaf : Subgroup H → Subgroup H → Prop) :
    {sizes : List ℕ} → KernelTree H sizes → Subgroup H → Prop
  | _, .leaf N, A => leaf A N
  | _, .node _ children, A => ∃ B : Subgroup H, B≤A ∧
    (∀ i, ((children i).target.comap B.subtype).Normal) ∧
    ∀ i, (children i).readyWith leaf B

/-- At a branch the path retains the normalizers of all sibling targets. -/
def KernelTree.paths : {sizes : List ℕ} → KernelTree H sizes → Set (Subgroup H × Subgroup H)
  | _, .leaf N => {(⊤,N)}
  | _, .node _ children => {p | ∃ i, ∃ q∈(children i).paths,
      p=((⨅ j, Subgroup.normalizer ((children j).target : Set H)) ⊓ q.1,q.2)}

theorem KernelTree.ready_of_paths {sizes : List ℕ} (tree : KernelTree H sizes) (A : Subgroup H)
    {P : Subgroup H → Subgroup H → Prop}
    (each : ∀ p∈tree.paths, P (A ⊓ p.1) p.2) : tree.readyWith P A := by
  induction tree generalizing A with
  | leaf N =>
    change P A N
    simpa only [inf_top_eq] using each (⊤,N) (Set.mem_singleton _)
  | node pos children ih =>
    let Z := ⨅ j, Subgroup.normalizer ((children j).target : Set H)
    let B := A ⊓ Z
    refine ⟨B,inf_le_left,fun i => ?_,fun i => ih i B ?_⟩
    · apply Subgroup.normal_subgroupOf_of_le_normalizer
      exact le_trans inf_le_right (iInf_le _ i)
    · intro p hp
      have mem : (Z ⊓ p.1,p.2) ∈ (KernelTree.node pos children).paths := ⟨i,p,hp,rfl⟩
      simpa only [B,inf_assoc] using each (Z ⊓ p.1,p.2) mem

abbrev KernelTree.ready {sizes : List ℕ} (tree : KernelTree H sizes) (act : H →* G)
    (mark : H →* Mark) (S : Set G) (L : ℕ) (A : Subgroup H) :=
  tree.readyWith (fun B N => ∀ a : Mark, IsConj cycle a → ∃ w∈B, w∈N ∧ mark w=a ∧ Short S L (act w)) A

theorem KernelTree.mono {sizes : List ℕ} (tree : KernelTree H sizes) (A : Subgroup H)
    {P R : Subgroup H → Subgroup H → Prop} (changeLeaf : ∀ B N, P B N → R B N)
    (ready : tree.readyWith P A) : tree.readyWith R A := by
  induction tree generalizing A with
  | leaf N => exact changeLeaf A N ready
  | node _ children ih =>
    obtain ⟨B,sub,norm,rest⟩ := ready
    exact ⟨B,sub,norm,fun i => ih i B (rest i)⟩

theorem tree_word (act : H →* G) (mark : H →* Mark) {L : ℕ} {sizes : List ℕ}
    (tree : KernelTree H sizes) (A : Subgroup H) (ready : tree.ready act mark S L A)
    (a : Mark) (ca : IsConj cycle a) :
    ∃ w∈A, w∈tree.target ∧ mark w=a ∧ Short S (sizes.prod^3*L) (act w) := by
  induction tree generalizing A a with
  | leaf N => simpa [KernelTree.target] using ready a ca
  | @node sizes m pos children ih =>
    obtain ⟨B,sub,norm,subtree⟩ := ready
    let N (i : Fin m) := (children i).target.comap B.subtype
    let : ∀ i, (N i).Normal := norm
    have each (i : Fin m) (b : Mark) (cb : IsConj cycle b) :
        ∃ w∈N i, (mark.comp B.subtype) w=b ∧ Short S (sizes.prod^3*L) ((act.comp B.subtype) w) := by
      obtain ⟨w,wb,wn,eq,cost⟩ := ih i B (subtree i) b cb
      exact ⟨⟨w,wb⟩,wn,eq,cost⟩
    obtain ⟨w,all,eq,cost⟩ := intersect_prescribed (act.comp B.subtype) (mark.comp B.subtype)
      pos N each a ca
    exact ⟨w.val,sub w.property,Subgroup.mem_iInf.mpr all,eq,short_mono
      (le_of_eq (by rw [List.prod_cons,mul_pow,Nat.mul_assoc])) cost⟩

theorem derived_cycle (act : H →* G) (mark : H →* Mark) {L : ℕ}
    (lifts : ∀ a : Mark, IsConj cycle a → ∃ w : H, mark w=a ∧ Short S L (act w))
    (r : ℕ) (a : Mark) (ca : IsConj cycle a) :
    ∃ w ∈ derivedSeries H r, mark w=a ∧ Short S (4^r*L) (act w) := by
  induction r generalizing a with
  | zero =>
    obtain ⟨w,wa,wc⟩ := lifts a ca
    exact ⟨w,Subgroup.mem_top _,wa,by simpa using wc⟩
  | succ r ih =>
    obtain ⟨p,q,cp,cq,eq⟩ := split_cycle ca
    obtain ⟨u,um,up,uc⟩ := ih p cp
    obtain ⟨w,wm,wq,wc⟩ := ih q cq
    refine ⟨⁅u,w⁆,Subgroup.commutator_mem_commutator um wm,by rw [map_commutatorElement,up,wq,eq],?_⟩
    rw [map_commutatorElement,commutatorElement_def]
    exact short_mono (le_of_eq (by ring))
      (short_mul (short_mul (short_mul uc wc) (short_inv uc)) (short_inv wc))

/-- The derived depth is paid once per leaf path, even when the number of
levels grows. On a homogeneous block tree `sizes.prod` is its number of leaves. -/
theorem tree_word_of_derived_paths (act : H →* G) (mark : H →* Mark) {L r : ℕ} {sizes : List ℕ}
    (tree : KernelTree H sizes) (A : Subgroup H)
    (paths : tree.readyWith (fun B N => ∃ U : Subgroup H, (derivedSeries U r).map U.subtype ≤ B ⊓ N ∧
      ∀ a : Mark, IsConj cycle a → ∃ w : U, mark w.val=a ∧ Short S L (act w.val)) A)
    (a : Mark) (ca : IsConj cycle a) :
    ∃ w∈A, w∈tree.target ∧ mark w=a ∧ Short S (sizes.prod^3*(4^r*L)) (act w) := by
  apply tree_word act mark tree A _ a ca
  apply tree.mono A _ paths
  rintro B N ⟨U,sub,lifts⟩ b cb
  obtain ⟨w,wm,wb,wc⟩ := derived_cycle (act.comp U.subtype) (mark.comp U.subtype) lifts r b cb
  have both := sub (Subgroup.mem_map_of_mem U.subtype wm)
  exact ⟨w.val,both.1,both.2,wb,wc⟩

/-- A single soluble quotient at each path can include projections from all
its levels. The subgroups which are required to be normal may differ at every
internal node. -/
theorem tree_word_of_path_models (act : H →* G) (mark : H →* Mark) {L r : ℕ} {sizes : List ℕ}
    (tree : KernelTree H sizes) (A : Subgroup H)
    (paths : tree.readyWith (fun B N => ∃ (U : Subgroup H) (Q : Type*) (_ : Group Q) (f : U →* Q),
      derivedSeries Q r=⊥ ∧ f.ker.map U.subtype ≤ B ⊓ N ∧
      ∀ a : Mark, IsConj cycle a → ∃ w : U, mark w.val=a ∧ Short S L (act w.val)) A)
    (a : Mark) (ca : IsConj cycle a) :
    ∃ w∈A, w∈tree.target ∧ mark w=a ∧ Short S (sizes.prod^3*(4^r*L)) (act w) := by
  apply tree_word_of_derived_paths act mark tree A _ a ca
  apply tree.mono A _ paths
  rintro B N ⟨U,Q,inst,f,depth,guard,lifts⟩
  let : Group Q := inst
  refine ⟨U,?_,lifts⟩
  rintro _ ⟨w,wm,rfl⟩
  have trivial := map_derivedSeries_le_derivedSeries f r (Subgroup.mem_map_of_mem f wm)
  rw [depth,Subgroup.mem_bot] at trivial
  exact guard (Subgroup.mem_map_of_mem U.subtype (show w∈f.ker from trivial))

/-- A path may have many local tests. They are merged inside the common path
stabilizer before the upward pass, so their cost enters only once. -/
theorem tree_word_of_path_kernels (act : H →* G) (mark : H →* Mark) {L r : ℕ}
    (pos : 0 < r) {sizes : List ℕ} (tree : KernelTree H sizes) (A : Subgroup H)
    (paths : tree.readyWith (fun B N => ∃ (U : Subgroup H) (K : Fin r → Subgroup U),
      (∀ i, (K i).Normal) ∧ (⨅ i, K i).map U.subtype ≤ B ⊓ N ∧
      ∀ i a, IsConj cycle a → ∃ w∈K i, mark w.val=a ∧ Short S L (act w.val)) A)
    (a : Mark) (ca : IsConj cycle a) :
    ∃ w∈A, w∈tree.target ∧ mark w=a ∧ Short S (sizes.prod^3*(r^3*L)) (act w) := by
  apply tree_word act mark tree A _ a ca
  apply tree.mono A _ paths
  rintro B N ⟨U,K,norm,guard,lifts⟩ b cb
  let : ∀ i, (K i).Normal := norm
  obtain ⟨w,all,wb,wc⟩ := intersect_prescribed (act.comp U.subtype) (mark.comp U.subtype) pos K lifts b cb
  have both := guard (Subgroup.mem_map_of_mem U.subtype (Subgroup.mem_iInf.mpr all))
  exact ⟨w.val,both.1,both.2,wb,wc⟩

end BabaiSeressNestedKernels
