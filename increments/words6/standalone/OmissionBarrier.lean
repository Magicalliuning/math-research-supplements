import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Monotone.Basic

/-!
Small omissions obstruct uniform word representations.
Liuning Peng (Magicalliuning), with AI assistance from OpenAI Codex.
Standalone lower-bound lemma from the even-side incidence graph proof.
See the work on crown graphs by Glen, Kitaev and Pyatkin for background
on cyclic decomposition. The proof below only requires a common neighbour
for every triple when establishing the decomposition.
-/

namespace EvenOmission
section Tracks
abbrev Track := ℤ → ℤ

def sh (x : Track) (a : ℤ) : Track := fun i => x (i + a)

def Inter (x y : Track) : Prop := ∀ i, x (i-1) < y i ∧ y i < x i

def Alt (x y : Track) : Prop := ∃ a, Inter (sh x a) y

def Sync (x y : Track) : Prop := ∀ i, x (i-1) < y i ∧ y (i-1) < x i

variable {x y z : Track} {a b c : ℤ}

@[simp] theorem sh_zero (x : Track) : sh x 0 = x := by ext i; simp [sh]

theorem sh_sh (x : Track) (a b : ℤ) : sh (sh x a) b = sh x (b+a) := by
  ext i
  simp [sh, add_assoc]

theorem Inter.move (h : Inter x y) (a : ℤ) : Inter (sh x a) (sh y a) := by
  intro i
  simpa only [sh, show i-1+a = i+a-1 by omega] using h (i+a)

theorem Sync.move (h : Sync x y) (a : ℤ) : Sync (sh x a) (sh y a) := by
  intro i
  simpa only [sh, show i-1+a = i+a-1 by omega] using h (i+a)

theorem Inter.sync (h : Inter x z) (g : Inter y z) : Sync x y :=
  fun i => ⟨lt_trans (h i).1 (g i).2, lt_trans (g i).1 (h i).2⟩

theorem Alt.unshift (h : Alt (sh x a) (sh y b)) : Alt x y := by
  obtain ⟨d,hd⟩ := h
  refine ⟨-b+(d+a), ?_⟩
  simpa only [sh_sh, neg_add_cancel, sh_zero] using hd.move (-b)

theorem no_self (h : StrictMono x) : ¬ Alt x x := by
  rintro ⟨d,hd⟩
  have h₀ := hd 0
  simp only [sh] at h₀
  have h₁ := h.lt_iff_lt.mp h₀.1
  have h₂ := h.lt_iff_lt.mp h₀.2
  omega

theorem Sync.unique (m : StrictMono y) (n : ¬ Alt y x)
    (h : Sync x (sh y a)) (g : Sync x (sh y b)) : a = b := by
  have aux : ∀ u v, Sync x (sh y u) → Sync x (sh y v) → u < v → False := by
    intro u v hu hv huv
    apply n
    refine ⟨v, fun i => ⟨(hv i).2, ?_⟩⟩
    have H := (hu (i+1)).1
    rw [show i+1-1=i by omega] at H
    exact lt_of_lt_of_le H (m.monotone (show i+1+u ≤ i+v by omega))
  exact le_antisymm (le_of_not_gt (aux b a g h)) (le_of_not_gt (aux a b h g))

variable {L R : Type}

/-- Every triple, allowing repetitions, has a common right neighbour. -/
def Triple (E : L → R → Prop) : Prop :=
  ∀ x y z, ∃ r, E x r ∧ E y r ∧ E z r

/-- In these indices, each left layer precedes the next one in its entirety.
A right occurrence is between layers when restricted to its neighbours. -/
structure Layers (E : L → R → Prop) (X : L → Track) (Y : R → Track) : Prop where
  blocks : ∀ i j, Sync (X i) (X j)
  edges : ∀ i r, E i r ↔ Inter (X i) (Y r)

theorem align {E : L → R → Prop} {X : L → Track} {Y : R → Track}
    (base : L) (cover : Triple E)
    (mono : ∀ i, StrictMono (X i))
    (indep : ∀ i j, i ≠ j → ¬ Alt (X i) (X j))
    (rep : ∀ i r, E i r ↔ Alt (X i) (Y r)) :
    ∃ s : L → ℤ, ∃ t : R → ℤ,
      Layers E (fun i => sh (X i) (s i)) (fun r => sh (Y r) (t r)) := by
  classical
  have charts : ∀ i, ∃ a, Sync (X base) (sh (X i) a) := by
    intro i
    obtain ⟨r,h,g,_⟩ := cover base i i
    obtain ⟨a,ha⟩ := (rep base r).mp h
    obtain ⟨b,hb⟩ := (rep i r).mp g
    exact ⟨-a+b, by simpa only [sh_sh,neg_add_cancel,sh_zero] using (ha.sync hb).move (-a)⟩
  choose s hs using charts
  have unique : ∀ i a, Sync (X base) (sh (X i) a) → a = s i := by
    intro i a h
    refine h.unique (mono i) ?_ (hs i)
    by_cases e : i = base
    · subst i; exact no_self (mono base)
    exact indep i base e
  have blocks : ∀ i j, Sync (sh (X i) (s i)) (sh (X j) (s j)) := by
    intro i j
    obtain ⟨r,h,g,f⟩ := cover base i j
    obtain ⟨a,ha⟩ := (rep base r).mp h
    obtain ⟨b,hb⟩ := (rep i r).mp g
    obtain ⟨c,hc⟩ := (rep j r).mp f
    have p := (ha.sync hb).move (-a)
    have q := (ha.sync hc).move (-a)
    simp only [sh_sh,neg_add_cancel,sh_zero] at p q
    rw [← unique i _ p, ← unique j _ q]
    simpa only [sh_sh] using (hb.sync hc).move (-a)
  have rights : ∀ r, ∃ t, ∀ i, E i r → Inter (sh (X i) (s i)) (sh (Y r) t) := by
    intro r
    by_cases h : ∃ j, E j r
    · obtain ⟨j,hj⟩ := h
      obtain ⟨b,hb⟩ := (rep j r).mp hj
      refine ⟨s j-b, ?_⟩
      intro i hi
      obtain ⟨a,ha⟩ := (rep i r).mp hi
      have g := (hb.sync ha).move (s j-b)
      simp only [sh_sh,sub_add_cancel] at g
      have n : ¬ Alt (X i) (sh (X j) (s j)) := by
        intro hn
        have H : Alt (X i) (X j) := Alt.unshift (a := 0) (by simpa using hn)
        by_cases e : i = j
        · subst i; exact no_self (mono j) H
        exact indep i j e H
      rw [← g.unique (mono i) n (blocks j i)]
      simpa only [sh_sh] using ha.move (s j-b)
    · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩
  choose t ht using rights
  refine ⟨s,t,blocks, fun i r => ⟨ht r i, ?_⟩⟩
  intro h
  apply (rep i r).mpr
  exact Alt.unshift (a := s i) (b := t r) ⟨0,by simpa using h⟩

end Tracks

section Periods
variable {k : ℕ} {p : ℤ} {x y : Track}

def Regular (k : ℕ) (p : ℤ) (x : Track) : Prop :=
  ∀ i j : ℤ, x (i+j*k) = x i + j*p

def phase (hk : 0 < k) (t : ℤ) : Fin k :=
  ⟨(t%k).toNat, by have := Int.emod_lt_of_pos t (show (0 : ℤ) < k by omega); omega⟩

theorem phase_split (hk : 0 < k) (t : ℤ) :
    (↑(phase hk t).val : ℤ) + t/k * k = t := by
  change (↑(t % k).toNat : ℤ) + _ = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_ediv_mul]

theorem Regular.move (h : Regular k p x) (s : ℤ) : Regular k p (sh x s) := by
  intro i j
  unfold sh
  rw [show i+j*k+s=i+s+j*k by omega,h]

theorem Regular.reduce (h : Regular k p x) (hk : 0 < k) (t : ℤ) :
    x t = x (phase hk t).val + t/k*p := by
  rw [← h,phase_split hk]

theorem Regular.cmp (a : Regular k p x) (b : Regular k p y)
    (hk : 0 < k) (t : ℤ) :
    x t < y t ↔ x (phase hk t).val < y (phase hk t).val := by
  rw [a.reduce hk t,b.reduce hk t]
  omega

end Periods

abbrev Port (k : ℕ) := Bool × Fin k

variable {L R : Type} {k : ℕ} {E : L → R → Prop}

structure Trace (E : L → R → Prop) (k : ℕ) where
  cut : R → Port k → L → Prop
  exactMiss : ∀ x r, ¬ E x r ↔ ∃ s, cut r s x
  nested : ∀ r q s x y, cut r s x → cut q s y → cut r s y ∨ cut q s x
  one : ∀ r i x y, cut r (true,i) x → cut r (false,i) y → False
  conflict : ∀ r q, r ≠ q → (∃ x, E x r ∧ E x q) →
    (∀ i : Fin k, (∃ x, cut r (true,i) x ∧ ¬ cut q (true,i) x) ∨
                  (∃ x, cut q (false,i) x ∧ ¬ cut r (false,i) x)) → False

theorem trace_of_layers {X : L → Track} {Y : R → Track} {p : ℤ}
    (H : Layers E X Y) (hk : 0 < k)
    (a : ∀ x, Regular k p (X x)) (b : ∀ r, Regular k p (Y r))
    (d : ∀ x r i j, X x i ≠ Y r j)
    (n : ∀ r q, r ≠ q → ¬ Alt (Y r) (Y q)) : Nonempty (Trace E k) := by
  let cut (r : R) (s : Port k) (x : L) :=
    if s.1 then X x s.2.val < Y r s.2.val else Y r s.2.val < X x (s.2.val - (1:ℤ))
  have f : ∀ x r t, X x t < Y r t ↔ cut r (true,phase hk t) x :=
    fun x r t => (a x).cmp (b r) hk t
  have g : ∀ x r t, Y r t < X x (t-1) ↔ cut r (false,phase hk t) x := by
    intro x r t
    simpa only [cut,Bool.false_eq_true,↓reduceIte,sh,sub_eq_add_neg] using
      (b r).cmp ((a x).move (-1)) hk t
  refine ⟨⟨cut,?_,?_,?_,?_⟩⟩
  · intro x r
    rw [H.edges,Inter]
    constructor
    · intro he
      obtain ⟨t,h⟩ := not_forall.mp he
      have := d x r t t
      have := d x r (t-1) t
      by_cases lt : X x t < Y r t
      · exact ⟨_,(f _ _ _).mp lt⟩
      exact ⟨_,(g x r t).mp (by omega)⟩
    · rintro ⟨⟨c,i⟩,h⟩ he
      have := he i.val
      cases c <;> simp only [cut,Bool.false_eq_true,↓reduceIte] at h <;> omega
  · rintro r q ⟨c,i⟩ x y h l
    cases c <;> simp only [cut,Bool.false_eq_true,↓reduceIte] at h l ⊢ <;> omega
  · intro r i x y h l
    exact lt_asymm ((H.blocks y x) i.val).1 (lt_trans h l)
  · intro r q ne common h
    apply n q r ne.symm
    obtain ⟨x,hr,hq⟩ := common
    refine ⟨1,fun t => ?_⟩
    simp only [sh,sub_add_cancel]
    constructor
    · rcases h (phase hk t) with ⟨y,hy,l⟩ | ⟨y,hy,l⟩
      · have u := (f y r t).mpr hy
        have v := mt (f y q t).mp l
        omega
      have u := (g y q t).mpr hy
      have v := mt (g y r t).mp l
      omega
    have lo := ((H.edges x r).mp hr t).2
    have hi := ((H.edges x q).mp hq (t+1)).1
    rw [show t+1-1=t by omega] at hi
    exact lo.trans hi

def Single (E : L → R → Prop) : Prop :=
  ∀ x, ∃ r, ∀ z, ¬ E z r ↔ z = x

def Doubles (E : L → R → Prop) : Prop :=
  ∀ x y, x ≠ y → ∃ r, ∀ z, ¬ E z r ↔ z = x ∨ z = y

def Omissions (E : L → R → Prop) (k : ℕ) : Prop :=
  ∀ D : Finset L, D.Nonempty → D.card < k → ∃ r, ∀ z, ¬ E z r ↔ z ∈ D

theorem Omissions.single (h : Omissions E k) (hk : 3 ≤ k) : Single E := by
  classical
  intro x
  obtain ⟨r,q⟩ := h {x} (by simp) (by simp; omega)
  exact ⟨r,fun z => (q z).trans Finset.mem_singleton⟩

theorem Omissions.doubles (h : Omissions E k) (hk : 3 ≤ k) : Doubles E := by
  classical
  intro x y n
  obtain ⟨r,q⟩ := h {x,y} (by simp) (by rw [Finset.card_pair n]; omega)
  exact ⟨r,fun z => (q z).trans (by simp)⟩

theorem Single.triples [Fintype L] (h : Single E) (size : 4 ≤ Fintype.card L) :
    Triple E := by
  classical
  intro x y z
  have a := Finset.card_insert_le x ({y,z} : Finset L)
  have b := Finset.card_insert_le y ({z} : Finset L)
  rw [Finset.card_singleton] at b
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,y,z} : Finset L).card < Finset.univ.card by rw [Finset.card_univ]; omega)
  obtain ⟨r,q⟩ := h u
  refine ⟨r,?_,?_,?_⟩ <;> by_contra n
  · exact hu (by rw [← (q x).mp n]; simp)
  · exact hu (by rw [← (q y).mp n]; simp)
  · exact hu (by rw [← (q z).mp n]; simp)

namespace Trace

variable (T : Trace E k)

theorem miss {r : R} {s : Port k} {x : L} (h : T.cut r s x) : ¬ E x r :=
  (T.exactMiss _ _).mpr ⟨s,h⟩

/-- The first letter met from a port must belong to every nonempty cut there. -/
def Heads (f : Port k ≃ L) : Prop :=
  ∀ r s x, T.cut r s x → T.cut r s (f s)

theorem saturate [Fintype L] (h : Single E) :
    Fintype.card L ≤ 2*k ∧ (Fintype.card L = 2*k → ∃ f, T.Heads f) := by
  classical
  choose r hR using h
  have all : ∀ x, ∃ s, T.cut (r x) s x :=
    fun x => (T.exactMiss _ _).mp ((hR x x).mpr rfl)
  choose g hg using all
  have inj : Function.Injective g := by
    intro x y e
    rcases T.nested _ _ _ _ _ (hg x) (show T.cut (r y) (g x) y by rw [e]; exact hg y)
      with a|a
    · exact ((hR x y).mp (T.miss a)).symm
    exact (hR y x).mp (T.miss a)
  refine ⟨by simpa [Port] using Fintype.card_le_of_injective g inj, fun size => ?_⟩
  let u := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, by simp [Port,size]⟩)
  refine ⟨u.symm,fun q s x hx => ?_⟩
  have v : g (u.symm s) = s := u.apply_symm_apply s
  have p := hg (u.symm s)
  rw [v] at p
  rcases T.nested _ _ _ _ _ hx p with a|a
  · exact a
  exact ((hR _ _).mp (T.miss a)) ▸ hx

/-- A cut reaching another head on the same side must include the
opposite letter at this particular boundary. -/
def Guard (f : Port k ≃ L) (b : Bool) (i : Fin k) : Prop :=
  ∀ (r : R) (j : Fin k), j ≠ i →
    T.cut r (b,i) (f (b,j)) → ¬ E (f (!b,i)) r

theorem facing (f : Port k ≃ L) (heads : T.Heads f) (h : Doubles E) (i : Fin k) :
    ∃ b, T.Guard f b i := by
  have ne : f (true,i) ≠ f (false,i) := f.injective.ne (by simp)
  obtain ⟨r,D⟩ := h _ _ ne
  have where_cut : ∀ s x, T.cut r s x → s = (true,i) ∨ s = (false,i) := by
    intro s x hx
    exact ((D _).mp (T.miss (heads _ _ _ hx))).imp
      (fun e => f.injective e) (fun e => f.injective e)
  obtain ⟨s,a⟩ := (T.exactMiss _ _).mp ((D _).mpr (.inl rfl))
  obtain ⟨t,c⟩ := (T.exactMiss _ _).mp ((D _).mpr (.inr rfl))
  have cross : ∃ b : Bool, T.cut r (b,i) (f (!b,i)) := by
    rcases where_cut s _ a with e|e
    · subst s
      rcases where_cut t _ c with u|u
      · subst t; exact ⟨true,c⟩
      subst t; exact (T.one r i _ _ a c).elim
    subst s; exact ⟨false,a⟩
  obtain ⟨b,hb⟩ := cross
  refine ⟨b,fun q j ji hj => ?_⟩
  rcases T.nested _ _ _ _ _ hj hb with a'|a'
  · exact T.miss a'
  exfalso
  rcases (D _).mp (T.miss a') with g|g <;> exact ji (congrArg Prod.snd (f.injective g))

end Trace

/-- Make the selection use both sides. A new side with one index
requires no implication about any other index on that side. -/
theorem use_both (hk : 2 ≤ k) {P : Bool → Fin k → Prop}
    (h : ∀ i, ∃ b, P b i) :
    ∃ c : Fin k → Bool, Function.Surjective c ∧
      ∀ i j, c i = c j → j ≠ i → P (c i) i := by
  choose d hd using h
  by_cases u : Function.Surjective d
  · exact ⟨d,u,fun i _ _ _ => hd i⟩
  obtain ⟨a,ha⟩ := not_forall.mp u
  have nd : ∀ i, d i ≠ a := fun i e => ha ⟨i,e⟩
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  have yx : y ≠ x := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  let c : Fin k → Bool := fun i => if i = x then a else d i
  have cx : c x = a := if_pos rfl
  have cy : c y = d y := if_neg yx
  refine ⟨c,?_,?_⟩
  · intro b
    by_cases ba : b = a
    · exact ⟨x,cx.trans ba.symm⟩
    have aux : ∀ a b d : Bool, b ≠ a → d ≠ a → d = b := by decide
    exact ⟨y,cy.trans (aux a b (d y) ba (nd y))⟩
  · intro i j e ji
    by_cases eq : i = x
    · subst i
      exact (nd j (((show c j = d j from if_neg ji).symm.trans e.symm).trans cx)).elim
    rw [show c i = d i from if_neg eq]
    exact hd i

def Picked (E : L → R → Prop) (f : Port k ≃ L) (c : Fin k → Bool) (b : Bool) (r : R) :=
  ∀ a i, ¬ E (f (a,i)) r ↔ a = b ∧ c i = b

theorem Omissions.pick (h : Omissions E k) (f : Port k ≃ L)
    {c : Fin k → Bool} (both : Function.Surjective c) (b : Bool) :
    ∃ r, Picked E f c b r := by
  classical
  let I := Finset.univ.filter (fun i => c i = b)
  let D := I.image (fun i => f (b,i))
  obtain ⟨i,hi⟩ := both b
  obtain ⟨j,hj⟩ := both (!b)
  have non : D.Nonempty := ⟨_,Finset.mem_image_of_mem _
    (show i ∈ I by simp [I,hi])⟩
  have nj : j ∉ I := by cases b <;> simp [I,hj]
  have lt : I.card < k := by
    have l := Finset.card_lt_card (show I ⊂ Finset.univ from
      ⟨Finset.subset_univ _,fun sub => nj (sub (Finset.mem_univ j))⟩)
    simpa using l
  obtain ⟨r,hr⟩ := h D non (Finset.card_image_le.trans_lt lt)
  refine ⟨r,fun a t => (hr _).trans ?_⟩
  constructor
  · intro he
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp he
    have ep := f.injective e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ep
    exact ⟨rfl,(Finset.mem_filter.mp hp).2⟩
  · rintro ⟨rfl,ht⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)

namespace Trace
variable {T : Trace E k} {f : Port k ≃ L} {c : Fin k → Bool}

theorem each_slot (heads : T.Heads f)
    (guard : ∀ i j, c i = c j → j ≠ i → T.Guard f (c i) i)
    {b : Bool} {r : R} (h : Picked E f c b r) (i : Fin k) (ci : c i = b) :
    T.cut r (b,i) (f (b,i)) := by
  obtain ⟨⟨a,j⟩,t⟩ := (T.exactMiss _ _).mp ((h b i).mpr ⟨rfl,ci⟩)
  obtain ⟨e,cj⟩ := (h a j).mp (T.miss (heads _ _ _ t))
  subst a
  by_cases ij : i = j
  · subst j; exact t
  have g := guard j i (cj.trans ci.symm) ij
  rw [cj] at g
  have off := ((h _ _).mp (g r i ij t)).1
  cases b <;> contradiction

theorem absurd_trace [Fintype L] (T : Trace E k) (hk : 3 ≤ k)
    (size : Fintype.card L = 2*k) (om : Omissions E k) : False := by
  obtain ⟨f,heads⟩ := (T.saturate (om.single hk)).2 size
  obtain ⟨c,both,guard⟩ := use_both (by omega : 2 ≤ k) (T.facing f heads (om.doubles hk))
  obtain ⟨r,hr⟩ := om.pick f both true
  obtain ⟨q,hq⟩ := om.pick f both false
  obtain ⟨j,cj⟩ := both true
  have ne : r ≠ q := by
    rintro rfl
    exact (by decide : true ≠ false) ((hq true j).mp ((hr true j).mpr ⟨rfl,cj⟩)).1
  apply T.conflict r q ne
  · refine ⟨f (false,j),?_,?_⟩
    · by_contra g
      exact Bool.false_ne_true ((hr _ _).mp g).1
    by_contra g
    exact (by decide : true ≠ false) (cj.symm.trans ((hq _ _).mp g).2)
  intro i
  cases e : c i
  · exact .inr ⟨_,each_slot heads guard hq i e,
      fun cut => Bool.false_ne_true ((hr _ _).mp (T.miss cut)).1⟩
  · exact .inl ⟨_,each_slot heads guard hr i e,
      fun cut => (by decide : true ≠ false) ((hq _ _).mp (T.miss cut)).1⟩

end Trace

section Lists
variable {V : Type} [DecidableEq V]

def projection (w : List V) (a b : V) := w.filter fun x => decide (x = a ∨ x = b)

def Alternate (w : List V) (a b : V) : Prop :=
  List.IsChain (· ≠ ·) (projection w a b)

def countAt (w : List V) (a : V) (t : ℕ) := (w.take t).count a

def Ahead (w : List V) (a b : V) : Prop :=
  ∀ t, countAt w b t ≤ countAt w a t ∧ countAt w a t ≤ countAt w b t + 1

theorem alternate_iff (w : List V) {a b : V} (ne : a ≠ b) :
    Alternate w a b ↔ Ahead w a b ∨ Ahead w b a := by
  have swap (w : List V) (a b : V) : projection w b a = projection w a b := by
    unfold projection
    congr 1
    funext x
    simp only [or_comm]

  have ahead_cons {a b c : V} (w : List V) :
      Ahead (c::w) a b ↔
      ∀ t, countAt w b t + (if c=b then 1 else 0) ≤ countAt w a t + (if c=a then 1 else 0) ∧
           countAt w a t + (if c=a then 1 else 0) ≤ countAt w b t + (if c=b then 1 else 0) + 1 := by
    constructor
    · intro h t
      simpa only [countAt,List.take_succ_cons,List.count_cons,beq_iff_eq] using h (t+1)
    · intro h
      rintro (_|t)
      · simp [countAt]
      simpa only [countAt,List.take_succ_cons,List.count_cons,beq_iff_eq] using h t

  have ahead_iff (w : List V) {a b : V} (ne : a ≠ b) :
      Ahead w a b ↔ List.IsChain (· ≠ ·) (b :: projection w a b) := by
    induction w generalizing a b with
    | nil => simp [Ahead,countAt,projection]
    | cons c w ih =>
      rw [ahead_cons]
      have step : projection (c::w) a b =
          if c = a ∨ c = b then c :: projection w a b else projection w a b := by
        simp [projection,List.filter_cons]
      rw [step]
      by_cases ca : c = a
      · subst c
        simp only [ne,true_or,↓reduceIte,Nat.add_zero,List.isChain_cons_cons]
        rw [and_iff_right ne.symm,← swap w a b, ← ih ne.symm]
        unfold Ahead
        apply forall_congr'
        intro t
        omega
      by_cases cb : c = b
      · subst c
        simp only [ca,or_true,↓reduceIte,Nat.add_zero,List.isChain_cons_cons,ne_eq,
          not_true_eq_false,false_and,iff_false]
        intro h
        have z := (h 0).1
        simp [countAt] at z
      simp only [ca,cb,or_false,↓reduceIte,Nat.add_zero]
      exact ih ne

  rw [ahead_iff w ne,ahead_iff w ne.symm,swap w a b]
  unfold Alternate
  constructor
  · intro h
    cases e : projection w a b with
    | nil => exact .inl (.singleton b)
    | cons x xs =>
      rw [e] at h
      by_cases t : b = x
      · exact .inr (.cons_cons (ne.trans_eq t) h)
      exact .inl (.cons_cons t h)
  exact fun h => h.elim (fun g => g.tail) (fun g => g.tail)

/-- Read occurrences on the periodically repeated word. Prefix counts
give the inverse position function in one copy of the word. -/
theorem tracks_of_word {k : ℕ} (hk : 0 < k) (w : List V) (counts : ∀ a, w.count a = k) :
    ∃ P : V → Track, (∀ a, Regular k w.length (P a)) ∧
      (∀ a, StrictMono (P a)) ∧ (∀ a b, a ≠ b → ∀ i j, P a i ≠ P b j) ∧
      ∀ a b, a ≠ b → (Alt (P a) (P b) ↔ Alternate w a b) := by
  have step (a : V) (t : ℕ) : countAt w a (t+1) =
      countAt w a t + if w[t]? = some a then 1 else 0 := by
    unfold countAt
    rw [List.take_add_one,List.count_append]
    cases w[t]? with
    | none => simp
    | some c => simp [List.count_cons]
  have mono (a : V) : Monotone (countAt w a) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [step]
    exact Nat.le_add_right _ _
  have le (a : V) (t : ℕ) : countAt w a t ≤ k :=
    (counts a) ▸ (List.take_sublist t w).count_le a
  have positions : ∀ a : V, ∀ i : Fin k, ∃ p : ℕ, ∀ t, p < t ↔ i.val < countAt w a t := by
    intro a i
    have s : ∃ t, i.val < countAt w a t := ⟨w.length,by simp [countAt,counts]⟩
    have pos : 0 < Nat.find s := by
      by_contra! hn
      have h := Nat.find_spec s
      rw [Nat.eq_zero_of_le_zero hn] at h
      simp [countAt] at h
    refine ⟨Nat.find s - 1,fun t => ⟨fun h => ?_,fun h => ?_⟩⟩
    · exact lt_of_lt_of_le (Nat.find_spec s) (mono a (by omega))
    have := Nat.find_min' s h
    omega
  choose x hx using positions
  have cap (a : V) (i : Fin k) : x a i < w.length :=
    (hx a i _).mpr (by simp [countAt,counts])
  have here (a : V) (i : Fin k) : w[x a i]? = some a := by
    have n : ¬ i.val < countAt w a (x a i) :=
      fun e => lt_irrefl _ ((hx a i _).mpr e)
    have q := (hx a i _).mp (Nat.lt_succ_self _)
    rw [step] at q
    by_contra ne
    rw [if_neg ne] at q
    omega
  have apart (a b : V) (ne : a ≠ b) (i j : Fin k) : x a i ≠ x b j := by
    intro e
    have g := here a i
    rw [e,here b j] at g
    exact ne (Option.some.inj g.symm)
  have increasing (a : V) : StrictMono (x a) := by
    intro i j h
    have d : i.val < j.val := h
    have q := (hx a j _).mp (Nat.lt_succ_self _)
    rw [step] at q
    apply (hx a i _).mpr
    split at q <;> omega
  let P := fun a (t : ℤ) => (x a (phase hk t) : ℤ) + t/k * w.length
  have reg (a : V) : Regular k w.length (P a) := by
    intro i j
    have eq : phase hk (i+j*k) = phase hk i := by
      apply Fin.ext
      change ((i+j*k)%k).toNat = (i%k).toNat
      rw [Int.add_mul_emod_self_right]
    unfold P
    rw [eq,Int.add_mul_ediv_right _ _ (by omega : (k:ℤ) ≠ 0),Int.add_mul,Int.add_assoc]
  have val (a : V) (i : Fin k) : P a i.val = x a i := by
    have lt : (i.val : ℤ) < k := by omega
    have eq : phase hk i.val = i := by
      apply Fin.ext
      change ((i.val:ℤ)%k).toNat = i.val
      rw [Int.emod_eq_of_lt (by omega) lt]
      simp
    simp only [P,eq,Int.ediv_eq_zero_of_lt (by omega) lt,Int.zero_mul,Int.add_zero]
  have across (a b : V) (i j : ℤ) (lt : i/k < j/k) : P a i < P b j := by
    have e := Int.mul_le_mul_of_nonneg_right (show i/k+1 ≤ j/k by omega)
      (Int.natCast_nonneg w.length)
    rw [Int.add_mul,Int.one_mul] at e
    have hi := cap a (phase hk i)
    unfold P
    omega
  have strict (a : V) : StrictMono (P a) := by
    intro i j h
    by_cases d : i/k < j/k
    · exact across _ _ _ _ d
    have eq : i/k = j/k := le_antisymm (Int.ediv_le_ediv (by omega) h.le) (le_of_not_gt d)
    have hi := phase_split hk i
    have hj := phase_split hk j
    rw [eq] at hi
    have t : (phase hk i).val < (phase hk j).val := by omega
    have g := increasing a (show phase hk i < phase hk j from t)
    change x a (phase hk i) < x a (phase hk j) at g
    unfold P
    rw [eq]
    omega
  have dis (a b : V) (ne : a ≠ b) (i j : ℤ) : P a i ≠ P b j := by
    rcases lt_trichotomy (i/k) (j/k) with h|h|h
    · exact ne_of_lt (across _ _ _ _ h)
    · have g := apart a b ne (phase hk i) (phase hk j)
      unfold P
      rw [h]
      omega
    exact ne_of_gt (across _ _ _ _ h)
  let lead (a b : V) := ∀ t, P a t < P b t ∧ P b t < P a (t+1)
  have order (a b : V) (ne : a ≠ b) : lead a b ↔ Ahead w a b := by
    constructor
    · intro h t
      constructor
      · by_contra! e
        let i : Fin k := ⟨countAt w a t,lt_of_lt_of_le e (le b t)⟩
        have l := (h i.val).1
        rw [val,val] at l
        have bound := (hx b i t).mpr e
        exact lt_irrefl _ ((hx a i t).mp (by omega))
      · by_contra! e
        let i : Fin k := ⟨countAt w b t,by have := le a t; omega⟩
        let j : Fin k := ⟨i.val+1,lt_of_lt_of_le e (le a t)⟩
        have q : P b i.val < P a j.val := by
          have hj : (j.val:ℤ) = i.val+1 := by simp [j]
          rw [hj]
          exact (h i.val).2
        rw [val,val] at q
        have bound := (hx a j t).mpr e
        exact lt_irrefl _ ((hx b i t).mp (by omega))
    · intro h t
      have f := (reg a).cmp (reg b) hk t
      have g := (reg b).cmp ((reg a).move 1) hk t
      rw [val,val] at f
      simp only [sh,val] at g
      let i := phase hk t
      refine ⟨f.mpr ?_,g.mpr ?_⟩
      · have e := (hx b i (x b i+1)).mp (Nat.lt_succ_self _)
        have l := (hx a i _).mpr (lt_of_lt_of_le e (h _).1)
        exact Int.ofNat_lt.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ l) (apart a b ne i i))
      change (x b i : ℤ) < P a (i.val + 1)
      by_cases p : i.val+1 < k
      · let j : Fin k := ⟨i.val+1,p⟩
        have e := (hx a j (x a j+1)).mp (Nat.lt_succ_self _)
        have q := (h (x a j+1)).2
        have l := (hx b i (x a j+1)).mpr (by dsimp [j] at e q ⊢; omega)
        have hj : (j.val:ℤ) = i.val + 1 := by simp [j]
        rw [← hj,val]
        exact Int.ofNat_lt.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ l) (apart a b ne j i).symm)
      have q := (reg a) 0 1
      have hs := val a ⟨0,hk⟩
      simp only [Int.one_mul,Int.zero_add] at q
      have e := cap b i
      rw [show (i.val:ℤ)+1 = k by omega,q]
      have pos : 0 ≤ P a 0 := by
        change P a 0 = _ at hs
        omega
      omega
  refine ⟨P,reg,strict,dis,fun a b ne => ?_⟩
  rw [alternate_iff w ne,← order a b ne,← order b a ne.symm]
  constructor
  · rintro ⟨u,h⟩
    have pos : (0:ℤ) < k := by omega
    have low : 0 ≤ u := by
      by_contra! e
      apply lt_asymm (h 0).2
      apply across
      rw [Int.zero_ediv]
      exact Int.ediv_neg_of_neg_of_pos (by omega) pos
    have high : u ≤ 1 := by
      by_contra! e
      apply lt_asymm (h (k-1)).1
      apply across
      rw [Int.ediv_eq_zero_of_lt (show 0 ≤ (k:ℤ)-1 by omega) (by omega)]
      have : (1:ℤ) ≤ ((k:ℤ)-1-1+u)/k := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
      omega
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · right
      rw [sh_zero] at h
      intro t
      have g := (h (t+1)).1
      rw [show t+1-1=t by omega] at g
      exact ⟨(h t).2,g⟩
    · left; exact fun t => by simpa only [sh,sub_add_cancel] using h t
  · rintro (h|h)
    · exact ⟨1,fun t => by simpa only [sh,sub_add_cancel] using h t⟩
    refine ⟨0,?_⟩
    rw [sh_zero]
    intro t
    exact ⟨by simpa only [sub_add_cancel] using (h (t-1)).2,(h t).1⟩

end Lists

/-- On 2k left vertices, if all nonempty omission sets of cardinality
less than k occur, every ordinary uniform representation needs at least
k+1 copies. No restriction is put on the remaining right vertices. -/
theorem small_omission_barrier [Fintype L] [DecidableEq (L ⊕ R)]
    (hk : 3 ≤ k) (size : Fintype.card L = 2*k) (om : Omissions E k)
    (m : ℕ) (pos : 0 < m) (w : List (L ⊕ R)) (counts : ∀ a, w.count a = m)
    (left : ∀ x y : L, x ≠ y → ¬ Alternate w (.inl x) (.inl y))
    (right : ∀ r q : R, r ≠ q → ¬ Alternate w (.inr r) (.inr q))
    (edges : ∀ x r, E x r ↔ Alternate w (.inl x) (.inr r)) :
    k+1 ≤ m := by
  obtain ⟨P,hp,mono,dis,alt⟩ := tracks_of_word pos w counts
  let X := fun x => P (.inl x)
  let Y := fun r => P (.inr r)
  obtain ⟨base⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hL : ∀ i j, i ≠ j → ¬ Alt (X i) (X j) :=
    fun i j ne e => left i j ne ((alt _ _ (by simp [ne])).mp e)
  have hR : ∀ i j, i ≠ j → ¬ Alt (Y i) (Y j) :=
    fun i j ne e => right i j ne ((alt _ _ (by simp [ne])).mp e)
  have rep : ∀ x r, E x r ↔ Alt (X x) (Y r) :=
    fun x r => (edges x r).trans (alt _ _ (by simp)).symm
  obtain ⟨s,t,H⟩ := align base ((om.single hk).triples (by omega))
    (fun x => mono (.inl x)) hL rep
  obtain ⟨T⟩ := trace_of_layers H pos
    (fun x => (hp (.inl x)).move (s x)) (fun r => (hp (.inr r)).move (t r))
    (fun x r i j => dis (.inl x) (.inr r) (by simp) (i+s x) (j+t r))
    (fun r q ne e => hR r q ne e.unshift)
  have bound := (T.saturate (om.single hk)).1
  by_contra! h
  have eq : m = k := by omega
  subst m
  exact T.absurd_trace hk size om

end EvenOmission
