import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace SpareEdge
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Nonempty C]

structure System (V C : Type*) where
  N : V → Finset V
  L : V → Finset C
  ban : V → V → C → Option C
  loopless : ∀ v, v ∉ N v
  symm : ∀ v w, v ∈ N w → w ∈ N v
  rev : ∀ v w a b, w ∈ N v → ban v w b = some a → ban w v a = some b

variable (D : System V C)

def Good (S : Finset V) (f : V → C) : Prop :=
  ∀ v ∈ S, f v ∈ D.L v ∧ ∀ w ∈ S, w ∈ D.N v → D.ban v w (f w) ≠ some (f v)

omit [Nonempty C] [DecidableEq V] in
theorem available (v : V) (M : Finset V) (f : V → C) (few : M.card < (D.L v).card) :
    ∃ a ∈ D.L v, ∀ w ∈ M, D.ban v w (f w) ≠ some a := by
  by_contra! h
  let B := M.image (fun w => D.ban v w (f w))
  have inc : (D.L v).image some ⊆ B := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨w,hw,e⟩ := h a ha
    exact mem_image.mpr ⟨w,hw,e⟩
  have le := card_le_card inc
  rw [card_image_of_injective _ (Option.some_injective C)] at le
  exact (not_lt_of_ge (le.trans card_image_le)) few

omit [Nonempty C] in
theorem extend {S M : Finset V} {f : V → C} {v : V}
    (out : v ∉ S) (ok : Good D S f) (few : M.card < (D.L v).card)
    (relevant : ∀ w ∈ S, w ∈ D.N v → w ∈ M ∨ D.ban v w (f w)=none) :
    ∃ g, Good D (insert v S) g ∧ ∀ w ∈ S, g w=f w := by
  obtain ⟨a,ha,h⟩ := available D v M f few
  let g := Function.update f v a
  have old : ∀ w ∈ S, g w=f w := by
    intro w hw
    have e : w ≠ v := by rintro rfl; contradiction
    exact Function.update_of_ne e _ _
  have atv : g v=a := Function.update_self _ _ _
  have safe : ∀ w ∈ S, w ∈ D.N v → D.ban v w (g w) ≠ some (g v) := by
    intro w hw adj
    rw [old w hw,atv]
    rcases relevant w hw adj with hM | hn
    · exact h w hM
    · simp [hn]
  refine ⟨g, ?_, old⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | hsi
  · refine ⟨atv ▸ ha, ?_⟩
    intro w hw adj
    rcases mem_insert.mp hw with rfl | hw
    · exact False.elim (D.loopless _ adj)
    · exact safe _ hw adj
  · refine ⟨by rw [old i hsi]; exact (ok i hsi).1, ?_⟩
    intro w hw adj
    rcases mem_insert.mp hw with rfl | hw
    · intro clash
      exact safe i hsi (D.symm _ _ adj) (D.rev _ _ _ _ adj clash)
    · rw [old i hsi, old w hw]
      exact (ok i hsi).2 w hw adj

def Root (S : Finset V) (u : V) (c : C) : Prop :=
  u ∈ S ∧ c ∈ D.L u ∧
  ∃ t ∈ S.erase u, u ∈ D.N t ∧ D.ban t u c = none ∧
  ∀ R ⊆ S.erase u, R.Nonempty → R ≠ S.erase u →
    ∃ v ∈ R, ∃ w ∈ S.erase u, w ∉ R ∧ w ∈ D.N v

omit [Nonempty C] [DecidableEq C] in
theorem strict_drop {S R : Finset V} {v w : V}
    (sub : R ⊆ S) (hw : w ∈ S) (out : w ∉ R) (adj : w ∈ D.N v)
    (low : (D.N v ∩ S).card ≤ (D.L v).card) :
    (D.N v ∩ R).card < (D.L v).card := by
  apply lt_of_lt_of_le _ low
  apply card_lt_card
  constructor
  · exact inter_subset_inter_left sub
  · intro rev
    exact out (mem_inter.mp (rev (mem_inter.mpr ⟨adj,hw⟩))).2

omit [Nonempty C] in
theorem rooted_colour {S : Finset V} {u : V} {c : C}
    (root : Root D S u c)
    (low : ∀ v ∈ S, v ≠ u → (D.N v ∩ S).card ≤ (D.L v).card) :
    ∃ f, Good D S f := by
  obtain ⟨hu,hc,t,ht,ad,clear,cut⟩ := root
  suffices all : ∀ R ⊆ S.erase u, ∃ f, Good D (insert u R) f ∧ f u=c by
    obtain ⟨f,hf,_⟩ := all _ (Subset.refl _)
    rw [insert_erase hu] at hf
    exact ⟨f,hf⟩
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro sub
    have contain : insert u R ⊆ S := insert_subset hu (sub.trans (erase_subset _ _))
    by_cases emp : R=∅
    · subst R
      refine ⟨fun _ => c, ?_, rfl⟩
      simp [Good, hc, D.loopless]
    have step : ∃ v ∈ R, ∃ M : Finset V, M.card < (D.L v).card ∧
        ∀ w ∈ insert u (R.erase v), w ∈ D.N v → w ∈ M ∨ (w=u ∧ D.ban v u c=none) := by
      by_cases full : R=S.erase u
      · subst R
        refine ⟨t,ht,D.N t ∩ S.erase u,strict_drop D (erase_subset _ _) hu
          (notMem_erase _ _) ad (low t (mem_of_mem_erase ht) (mem_erase.mp ht).1), ?_⟩
        intro w hw adj
        rcases mem_insert.mp hw with rfl | hw
        · exact .inr ⟨rfl,clear⟩
        · exact .inl (mem_inter.mpr ⟨adj,mem_of_mem_erase hw⟩)
      obtain ⟨v,hv,w,hw,absent,adj⟩ := cut R sub (nonempty_iff_ne_empty.mpr emp) full
      have no : w ∉ insert u R := by simp [absent,(mem_erase.mp hw).1]
      refine ⟨v,hv,D.N v ∩ insert u R,strict_drop D contain (mem_of_mem_erase hw)
        no adj (low v (mem_of_mem_erase (sub hv)) (mem_erase.mp (sub hv)).1), ?_⟩
      intro x hx ax
      exact .inl (mem_inter.mpr ⟨ax,insert_subset_insert u (erase_subset _ _) hx⟩)
    obtain ⟨v,hv,M,few,rel⟩ := step
    obtain ⟨f,hf,fixu⟩ := ih (R.erase v) (erase_ssubset hv) ((erase_subset _ _).trans sub)
    have out : v ∉ insert u (R.erase v) := by simp [(mem_erase.mp (sub hv)).1]
    obtain ⟨g,hg,old⟩ := extend D out hf few (by
      intro w hw adj
      rcases rel w hw adj with yes | ⟨rfl,no⟩
      · exact .inl yes
      · exact .inr (by rw [fixu]; exact no))
    rw [insert_comm,insert_erase hv] at hg
    exact ⟨g,hg,(old _ (mem_insert_self _ _)).trans fixu⟩

def Split (S : Finset V) : Prop :=
  ∃ A B : Finset V, A ⊂ S ∧ B ⊂ S ∧
    (∀ v ∈ S, v ∈ A ↔ v ∉ B) ∧ (∀ v ∈ A, ∀ w ∈ B, w ∉ D.N v)

omit [Nonempty C] [DecidableEq C] in
theorem glue {A B S : Finset V} {f g : V → C}
    (sep : ∀ v ∈ S, v ∈ A ↔ v ∉ B)
    (cut : ∀ v ∈ A, ∀ w ∈ B, w ∉ D.N v)
    (hf : Good D A f) (hg : Good D B g) :
    Good D S (fun v => if v ∈ A then f v else g v) := by
  intro v hv
  by_cases va : v ∈ A
  · simp only [if_pos va]
    refine ⟨(hf v va).1, ?_⟩
    intro w hw adj
    have wa := (sep w hw).mpr (fun wb => cut v va w wb adj)
    rw [if_pos wa]
    exact (hf v va).2 w wa adj
  · have vb : v ∈ B := by by_contra no; exact va ((sep v hv).mpr no)
    simp only [if_neg va]
    refine ⟨(hg v vb).1, ?_⟩
    intro w hw adj
    have wa : w ∉ A := fun h => cut w h v vb (D.symm _ _ adj)
    have wb : w ∈ B := by by_contra no; exact wa ((sep w hw).mpr no)
    rw [if_neg wa]
    exact (hg v vb).2 w wb adj

theorem colour (S : Finset V)
    (shell : ∀ T ⊆ S, T.Nonempty →
      (∃ v ∈ T, (D.N v ∩ T).card < (D.L v).card) ∨
      Split D T ∨ (∃ u c, Root D T u c ∧ ∀ v ∈ T, v ≠ u → (D.N v ∩ T).card ≤ (D.L v).card)) :
    ∃ f, Good D S f := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S=∅
    · obtain ⟨c⟩ := ‹Nonempty C›
      exact ⟨fun _ => c, by simp [Good,emp]⟩
    rcases shell S (Subset.refl _) (nonempty_iff_ne_empty.mpr emp) with
      ⟨v,hv,few⟩ | ⟨A,B,ha,hb,sep,cut⟩ | ⟨u,c,r,low⟩
    · obtain ⟨f,hf⟩ := ih _ (erase_ssubset hv)
        (fun T hT => shell T (hT.trans (erase_subset _ _)))
      obtain ⟨g,hg,_⟩ := extend D (notMem_erase v S) hf few
        (fun w hw ad => .inl (mem_inter.mpr ⟨ad,mem_of_mem_erase hw⟩))
      rw [insert_erase hv] at hg
      exact ⟨g,hg⟩
    · obtain ⟨f,hf⟩ := ih A ha (fun T hT => shell T (hT.trans ha.1))
      obtain ⟨g,hg⟩ := ih B hb (fun T hT => shell T (hT.trans hb.1))
      exact ⟨_,glue D sep cut hf hg⟩
    · exact rooted_colour D r low

theorem exchange (k b r : ℕ) (h : k=b+r) (two : 2≤r)
    (maximal : b+(r-2)+3≤k) : False := by omega

theorem budget (q l r k t : ℕ) (opt : k=q+2*l+r)
    (pay : t≤2*q+4*l+2*r) : t≤2*k := by omega

def purchased (S : Finset V) (F : V → Finset C) (f : V → C) : Finset C :=
  S.biUnion (fun v => (F v).erase (f v))

omit [Nonempty C] [DecidableEq V] in
theorem pay_mem {S : Finset V} {F : V → Finset C} {f : V → C} {v : V} {a : C}
    (hv : v ∈ S) (ha : a ∈ F v) (ne : a ≠ f v) :
    a ∈ purchased S F f :=
  mem_biUnion.mpr ⟨v,hv,mem_erase.mpr ⟨ne,ha⟩⟩

omit [Nonempty C] [DecidableEq V] in
theorem pay_size {S : Finset V} {F : V → Finset C} {f : V → C}
    (three : ∀ v ∈ S, (F v).card=3) (valid : ∀ v ∈ S, f v ∈ F v) :
    (purchased S F f).card ≤ 2*S.card := by
  calc
    _ ≤ ∑ v ∈ S, ((F v).erase (f v)).card := card_biUnion_le
    _ = ∑ _v ∈ S, 2 := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      rw [card_erase_of_mem (valid v hv),three v hv]
    _ = 2*S.card := by simp [Nat.mul_comm]

def Witness (S : Finset V) (F : V → Finset C) (Q : Finset C) : Prop :=
  (∃ v ∈ S, Q=F v) ∨
  (∃ v ∈ S, ∃ a ∈ F v, a ∈ Q ∧ a ∉ D.L v) ∨
  (∃ v ∈ S, ∃ w ∈ S, w ∈ D.N v ∧
    ∃ a ∈ F v, ∃ b ∈ F w, a ∈ Q ∧ b ∈ Q ∧ D.ban v w b=some a)

omit [Nonempty C] [DecidableEq V] in
theorem hits {S : Finset V} {F : V → Finset C} {f : V → C} {Q : Finset C}
    (three : ∀ v ∈ S, (F v).card=3)
    (sub : ∀ v ∈ S, D.L v ⊆ F v)
    (ok : Good D S f) (witness : Witness D S F Q) :
    ∃ a ∈ Q, a ∈ purchased S F f := by
  rcases witness with ⟨v,hv,rfl⟩ | ⟨v,hv,a,ha,aq,no⟩ |
    ⟨v,hv,w,hw,ad,a,ha,b,hb,aq,bq,ban⟩
  · have h : 0 < ((F v).erase (f v)).card := by
      rw [card_erase_of_mem (sub v hv (ok v hv).1), three v hv]
      decide
    obtain ⟨a,ae⟩ := card_pos.mp h
    exact ⟨a,mem_of_mem_erase ae,mem_biUnion.mpr ⟨v,hv,ae⟩⟩
  · have ne : a ≠ f v := by rintro rfl; exact no (ok v hv).1
    exact ⟨a,aq,pay_mem hv ha ne⟩
  · by_cases na : a=f v
    · have nb : b ≠ f w := by
        intro e
        rw [na,e] at ban
        exact (ok v hv).2 w hw ad ban
      exact ⟨b,bq,pay_mem hw hb nb⟩
    · exact ⟨a,aq,pay_mem hv ha na⟩

theorem integral_cover (S : Finset V) (F : V → Finset C)
    (three : ∀ v ∈ S, (F v).card=3)
    (sub : ∀ v ∈ S, D.L v ⊆ F v)
    (shell : ∀ T ⊆ S, T.Nonempty →
      (∃ v ∈ T, (D.N v ∩ T).card < (D.L v).card) ∨
      Split D T ∨ (∃ u c, Root D T u c ∧ ∀ v ∈ T, v ≠ u → (D.N v ∩ T).card ≤ (D.L v).card))
    (pre : Finset C) (q : ℕ) (fee : pre.card ≤ 2*q)
    (triangles : Finset C → Prop)
    (record : ∀ Q, triangles Q → (∃ a ∈ Q, a ∈ pre) ∨ Witness D S F Q) :
    ∃ E : Finset C, E.card ≤ 2*(q+S.card) ∧
      ∀ Q, triangles Q → ∃ a ∈ Q, a ∈ E := by
  obtain ⟨f,hf⟩ := colour D S shell
  refine ⟨pre ∪ purchased S F f, ?_, ?_⟩
  · have h := pay_size three (fun v hv => sub v hv (hf v hv).1)
    have h' := card_union_le pre (purchased S F f)
    omega
  intro Q hQ
  rcases record Q hQ with ⟨a,hq,hp⟩ | cert
  · exact ⟨a,hq,mem_union_left _ hp⟩
  obtain ⟨a,hq,hp⟩ := hits D three sub hf cert
  exact ⟨a,hq,mem_union_right _ hp⟩

section Records
variable {I P : Type*} [Finite I] [DecidableEq P]
def weight (M : I → Finset P) (i : I) (p : P) : ℕ :=
  if p ∈ M i then (if (M i).card=1 then 2 else 1) else 0

omit [Finite I] in
theorem two_units (M : I → Finset P) (i : I) (allM : Finset P)
    (present : (M i).Nonempty) (incl : M i ⊆ allM) :
    2 ≤ ∑ p ∈ allM, weight M i p := by
  have pos := card_pos.mpr present
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg incl (f := weight M i)
    (fun _ _ _ => Nat.zero_le _))
  have eq : (∑ p ∈ M i, weight M i p) = (M i).card * (if (M i).card=1 then 2 else 1) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun p hp => by simp [weight,hp])
  rw [eq]
  split <;> omega

omit [Finite I] in
theorem capacity (M : I → Finset P) (S : Finset I) (p : P)
    (two : (S.filter (fun i => p ∈ M i)).card ≤ 2)
    (sole : ∀ i ∈ S, p ∈ M i → (M i).card=1 →
      ∀ j ∈ S, p ∈ M j → i=j) :
    ∑ i ∈ S, weight M i p ≤ 2 := by
  classical
  by_cases h : ∃ i ∈ S, p ∈ M i ∧ (M i).card=1
  · obtain ⟨i,hi,hp,he⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simp [weight,hp,he]
    · intro j hj ji
      have out : p ∉ M j := fun pj => ji (sole i hi hp he j hj pj).symm
      simp [weight,out]
  · have e : (∑ i ∈ S, weight M i p) = ∑ i ∈ S, if p ∈ M i then 1 else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      by_cases pi : p ∈ M i
      · have nn : (M i).card ≠ 1 := fun he => h ⟨i,hi,pi,he⟩
        simp [weight,pi,nn]
      · simp [weight,pi]
    rw [e, ← sum_filter]
    simpa using two

theorem assign (M : I → Finset P) (pos : ∀ i, (M i).Nonempty)
    (two : ∀ (S : Finset I) p, (S.filter (fun i => p ∈ M i)).card ≤ 2)
    (sole : ∀ i p, p ∈ M i → (M i).card=1 → ∀ j, p ∈ M j → i=j) :
    ∃ f : I → P, Function.Injective f ∧ ∀ i, f i ∈ M i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' M).mp
  intro S
  let U := S.biUnion M
  change S.card ≤ U.card
  suffices 2*S.card ≤ 2*U.card by omega
  calc
    2*S.card = ∑ _i ∈ S, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ S, ∑ p ∈ U, weight M i p := by
      refine sum_le_sum ?_
      intro i hi
      exact two_units M i U (pos i) (fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩)
    _ = ∑ p ∈ U, ∑ i ∈ S, weight M i p := sum_comm
    _ ≤ ∑ _p ∈ U, 2 := sum_le_sum (fun p _ =>
      capacity M S p (two S p) (fun i _ hp h j _ => sole i p hp h j))
    _ = 2*U.card := by simp [Nat.mul_comm]
end Records

#print axioms available
#print axioms extend
#print axioms strict_drop
#print axioms rooted_colour
#print axioms glue
#print axioms colour
#print axioms exchange
#print axioms budget
#print axioms pay_mem
#print axioms pay_size
#print axioms hits
#print axioms integral_cover
#print axioms two_units
#print axioms capacity
#print axioms assign

end SpareEdge
