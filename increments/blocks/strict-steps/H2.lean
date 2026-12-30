import OMAReductions.R_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1
import Mathlib

/-!
# Wide profiles in the high-mean strict-slack branch

Liuning Peng with OpenAI Codex.
Credit: @Magicalliuning

The argument proves the integer conclusion of Denewade 2.27 for
all 2K ≤ n+1. The original Lean statement is by @SkylerIreland.
The role of the zeros is to cover the spread of positive lengths.
The length exchange uses the irreducible pair bound of Sahs, Sissokho
and Torf (Theorem 1, arXiv:1212.2690). Positive grouping follows
@Alex-Bouchet and Chen, Fu, Wang and Zhou (Theorem 1.1,
doi 10.11650/twjm/1500407887). When the zero allowance is too small,
use whole batches, an extension of @Alex-Bouchet's pair method.
All three ingredients are proved in this file.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace OMA.P_DenewadeWide
section Implementation
namespace Fill
lemma pool {m : ℕ} (a : Fin m → ℕ) (v : ℕ) :
    ∑ i, Multiset.replicate (a i) v = Multiset.replicate (∑ i, a i) v := by
  let f : ℕ →+ Multiset ℕ :=
    { toFun := fun k => Multiset.replicate k v
      map_zero' := by simp
      map_add' := fun _ _ => Multiset.replicate_add _ _ _ }
  exact (map_sum f a univ).symm

end Fill

/-!
Free positions and endpoints with sorted displacements.
Liuning Peng with OpenAI Codex. Inspired by the prescribed-sums algorithm
of Chen, Fu, Wang and Zhou (Taiwanese J. Math. 2005, Theorem 1.1).
-/
open Finset
namespace PrescribedSums

private def before (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (· < k)).card
private def after (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (k ≤ ·)).card
private def free (S : Finset ℕ) (k : ℕ) : ℕ := ((range k) \ S).card

lemma parts (S : Finset ℕ) (k : ℕ) : before S k + after S k = S.card := by
  simpa only [before,after,not_lt] using card_filter_add_card_filter_not (s:=S) (· < k)

lemma slots (S : Finset ℕ) (k : ℕ) : free S k + before S k = k := by
  have e : S.filter (· < k) = range k ∩ S := by ext; simp [and_comm]
  unfold before free
  rw [e,card_sdiff_add_card_inter,card_range]

lemma before_succ (S : Finset ℕ) (k : ℕ) :
    before S (k+1) = before S k + if k ∈ S then 1 else 0 := by
  by_cases h : k ∈ S
  · have e : S.filter (· < k+1) = insert k (S.filter (· < k)) := by
      ext i; simp [le_iff_lt_or_eq]; grind
    rw [before,e,card_insert_of_notMem (by simp),if_pos h,before]
  · have e : S.filter (· < k+1) = S.filter (· < k) := by
      ext i; simp; grind
    rw [before,e,if_neg h,before,add_zero]

lemma ext_after {S T : Finset ℕ} (h : ∀ k, after S k = after T k) : S = T := by
  ext k
  have a := before_succ S k
  have b := before_succ T k
  have hs := parts S k
  have ht := parts T k
  have hs' := parts S (k+1)
  have ht' := parts T (k+1)
  have := h k
  have := h (k+1)
  split_ifs at a b <;> first | tauto | omega

lemma free_mono (S : Finset ℕ) : Monotone (free S) := by
  intro i j ij
  exact card_le_card (sdiff_subset_sdiff (range_mono ij) (Subset.refl _))

lemma available (S : Finset ℕ) (i : ℕ) : ∃ k, i < free S (k+1) := by
  refine ⟨i+S.card,?_⟩
  have := slots S (i+S.card+1)
  have := parts S (i+S.card+1)
  omega

private def slot (S : Finset ℕ) (i : ℕ) := Nat.find (available S i)

lemma slot_spec (S : Finset ℕ) (i : ℕ) :
    free S (slot S i) = i ∧ slot S i ∉ S ∧ free S (slot S i + 1) = i+1 := by
  have hi : i < free S (slot S i + 1) := Nat.find_spec (available S i)
  have le : free S (slot S i) ≤ i := by
    by_cases z : slot S i = 0
    · simp [z,free]
    · have v := Nat.find_min (available S i) (show slot S i - 1 < slot S i by omega)
      rw [Nat.sub_add_cancel (by omega)] at v
      omega
  have s := slots S (slot S i)
  have t := slots S (slot S i+1)
  rw [before_succ] at t
  split_ifs at t with ht
  · omega
  · exact ⟨by omega,ht,by omega⟩

lemma earlier (S : Finset ℕ) (i k : ℕ) :
    slot S i < k ↔ i + before S k < k := by
  have := slots S k
  constructor
  · intro lt
    have h := free_mono S (show slot S i + 1 ≤ k by omega)
    rw [(slot_spec S i).2.2] at h
    omega
  · intro h
    by_contra! bad
    have e := free_mono S bad
    rw [(slot_spec S i).1] at e
    omega

lemma slot_le (S : Finset ℕ) (i : ℕ) : slot S i ≤ i + S.card := by
  have := slots S (slot S i)
  have := parts S (slot S i)
  have := (slot_spec S i).1
  omega

lemma slot_strict (S : Finset ℕ) : StrictMono (slot S) := by
  intro i j ij
  rw [earlier]
  have := slots S (slot S j)
  have := (slot_spec S j).1
  omega

variable {a : ℕ}

private def route (u : Fin a → ℕ) (S : Finset ℕ) :=
  univ.image fun i => slot S i.val + u i

private def tailCount (u : Fin a → ℕ) (l : ℕ) := (univ.filter fun i => l ≤ u i).card

lemma start_strict {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) :
    StrictMono (fun i : Fin a => slot S i.val + u i) := by
  intro i j lt
  exact Nat.add_lt_add_of_lt_of_le (slot_strict S lt) (hu lt.le)

lemma route_card {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) :
    (route u S).card = a := by
  rw [route,card_image_of_injective _ (start_strict hu S).injective,card_univ,Fintype.card_fin]

lemma after_route {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) (l : ℕ) :
    after (route u S) l = tailCount (fun i => slot S i.val + u i) l := by
  rw [after,route,filter_image,card_image_of_injective _ (start_strict hu S).injective]
  rfl

lemma tail_le (u : Fin a → ℕ) (l : ℕ) : tailCount u l ≤ a := by
  simpa [tailCount] using card_filter_le (univ : Finset (Fin a)) (fun i => l ≤ u i)

lemma tail_iff {u : Fin a → ℕ} (hu : Monotone u) (l w : ℕ) (hw : w < a) :
    tailCount u l ≤ w ↔ u ⟨a-1-w,by omega⟩ < l := by
  let j : Fin a := ⟨a-1-w,by omega⟩
  change _ ↔ u j < l
  have h (k : ℕ) (hk : k ≤ a) :
      (univ.filter fun i : Fin a => k ≤ i.val).card = a-k := by
    by_cases kk : k = a
    · have e : (univ.filter fun i : Fin a => k ≤ i.val) = ∅ := by ext; simp; omega
      rw [e,card_empty]; omega
    have e : (univ.filter fun i : Fin a => k ≤ i.val) =
        (Finset.Ici (⟨k,by omega⟩ : Fin a)) := by
      ext; simp [Fin.le_def]
    rw [e,Fin.card_Ici]
  constructor
  · intro H
    by_contra! ge
    have le : a-j.val ≤ tailCount u l := by
      rw [← h _ j.isLt.le]
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ge.trans (hu (mem_filter.mp hi).2)⟩
    dsimp [j] at le; omega
  · intro H
    have le : tailCount u l ≤ a-(j.val+1) := by
      rw [← h _ j.isLt]
      apply card_le_card
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! bad
      have := hu (show i ≤ j from Nat.le_of_lt_succ bad)
      have := (mem_filter.mp hi).2
      omega
    dsimp [j] at le; omega

end PrescribedSums

/-!
A cut formula for the tail counts of sorted displacements.
Liuning Peng with OpenAI Codex. See Slots for the source.
-/
open Finset
namespace PrescribedSums
variable {a b a' b' : ℕ}

/-- When all offsets are at least d, the cut can be taken at most l-d.
Using d=1 for the negative displacements makes the recursion well-founded. -/
lemma tail_cut {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) (l w d : ℕ)
    (lower : ∀ i, d ≤ u i) :
    after (route u S) l ≤ w ↔
    ∃ k, k ≤ l-d ∧ a + before S k ≤ w+k ∧ tailCount u (l+1-k) ≤ w := by
  rw [after_route hu]
  by_cases wide : a ≤ w
  · exact ⟨fun _ => ⟨0,Nat.zero_le _,by simp [before]; exact wide,(tail_le _ _).trans wide⟩,
      fun _ => (tail_le _ _).trans wide⟩
  have wa : w < a := by omega
  let j : Fin a := ⟨a-1-w,by omega⟩
  have ej : j.val = a-1-w := rfl
  rw [tail_iff (start_strict hu S).monotone l w wa]
  change slot S j.val + u j < l ↔ _
  constructor
  · intro e
    have dl := lower j
    have first := (earlier S j.val (slot S j.val + 1)).mp (Nat.lt_succ_self (slot S j.val))
    refine ⟨slot S j.val + 1,by omega,by omega,(tail_iff hu _ w wa).mpr ?_⟩
    change u j < _
    omega
  · rintro ⟨k,kl,bound,tails⟩
    have es := (earlier S j.val k).mpr (by omega)
    have eo : u j < l+1-k := (tail_iff hu _ w wa).mp tails
    omega

lemma route_compare {u : Fin a → ℕ} {v : Fin b → ℕ}
    (hu : Monotone u) (hv : Monotone v) (S T : Finset ℕ)
    (l extra d : ℕ) (lo : ∀ j, d ≤ v j)
    (step : ∀ k, k ≤ l-d → a + before S k ≤ b + before T k + extra)
    (raw : ∀ k, 1 ≤ k → tailCount u k ≤ tailCount v k + extra) :
    after (route u S) l ≤ after (route v T) l + extra := by
  obtain ⟨k,kl,hk,tk⟩ := (tail_cut hv T l _ d lo).mp le_rfl
  have := step k kl
  have := raw (l+1-k) (by omega)
  exact (tail_cut hu S l _ 0 (fun _ => Nat.zero_le _)).mpr ⟨k,by omega,by omega,by omega⟩

lemma route_local {u : Fin a → ℕ} (hu : Monotone u) (S T : Finset ℕ)
    (l d : ℕ) (lo : ∀ i, d ≤ u i)
    (step : ∀ k, k ≤ l-d → before S k = before T k) :
    after (route u S) l = after (route u T) l := by
  apply le_antisymm
  · exact route_compare hu hu S T l 0 d lo (fun k hk => by rw [step k hk,add_zero]) (fun _ _ => le_rfl)
  · exact route_compare hu hu T S l 0 d lo (fun k hk => by rw [step k hk,add_zero]) (fun _ _ => le_rfl)

theorem simultaneous {u : Fin a → ℕ} {v : Fin b → ℕ}
    (hu : Monotone u) (hv : Monotone v) (pos : ∀ j, 1 ≤ v j) :
    ∃ S T : Finset ℕ, S = route u T ∧ T = route v S := by
  let f := fun S => route u (route v S)
  have step (S T : Finset ℕ) (l : ℕ)
      (p : ∀ k, k < l → before S k = before T k) :
      after (f S) l = after (f T) l := by
    apply route_local hu _ _ l 0 (fun _ => Nat.zero_le _)
    intro k kl
    by_cases z : k = 0
    · simp [z,before]
    have eq := route_local hv S T k 1 pos (fun h hh => p h (by omega))
    have h1 := parts (route v S) k
    have h2 := parts (route v T) k
    rw [route_card hv] at h1 h2
    omega
  let seq : ℕ → Finset ℕ := fun n => (f^[n]) ∅
  have nxt (n) : seq (n+1) = f (seq n) := Function.iterate_succ_apply' f n _
  have card (n) : (seq (n+1)).card = a := by rw [nxt]; exact route_card hu _
  have stable (n : ℕ) : ∀ k ≤ n, after (seq (n+1)) k = after (seq (n+2)) k := by
    induction n with
    | zero =>
      intro k hk
      rw [show k = 0 by omega,nxt 0,nxt 1]
      exact step _ _ _ (fun i hi => by omega)
    | succ n ih =>
      intro k hk
      rw [nxt (n+1),nxt (n+2)]
      apply step
      intro i hi
      have e := ih i (by omega)
      have h1 := parts (seq (n+1)) i
      have h2 := parts (seq (n+2)) i
      rw [card] at h1 h2
      omega
  let M := a+b+∑ i, u i
  have bound (n k : ℕ) (big : M < k) : after (seq (n+1)) k = 0 := by
    rw [nxt]
    unfold after
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨x,hx⟩ := card_pos.mp p
    obtain ⟨e,le⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have bs := slot_le (route v (seq n)) i.val
    rw [route_card hv] at bs
    have us : u i ≤ ∑ j, u j := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold M at big
    omega
  refine ⟨seq (M+1),route v (seq (M+1)),?_,rfl⟩
  change seq (M+1) = f (seq (M+1))
  rw [← nxt]
  apply ext_after
  intro k
  rcases le_or_gt k M with h|h
  · exact stable M k h
  · rw [bound M k h,bound (M+1) k h]

end PrescribedSums

/-!
Simultaneous comparison of the two endpoint profiles.
Liuning Peng with OpenAI Codex, building on the sorted-displacement
construction of Chen, Fu, Wang and Zhou.
-/
namespace PrescribedSums
open Finset

private structure Demands where
  a : ℕ
  b : ℕ
  u : Fin a → ℕ
  v : Fin b → ℕ
  hu : Monotone u
  hv : Monotone v
  pos : ∀ j, 1 ≤ v j

private structure Matching (d : Demands) where
  S : Finset ℕ
  T : Finset ℕ
  up : S = route d.u T
  down : T = route d.v S

private noncomputable def solve (d : Demands) : Matching d :=
  let h := simultaneous d.hu d.hv d.pos
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2⟩

variable {d e : Demands}

theorem Matching.sc (m : Matching d) : m.S.card = d.a := by rw [m.up,route_card d.hu]
theorem Matching.tc (m : Matching d) : m.T.card = d.b := by rw [m.down,route_card d.hv]

private def Dominates (e d : Demands) : Prop :=
  d.a + d.b ≤ e.a+e.b ∧
  (∀ k, 1 ≤ k → tailCount d.u k ≤ tailCount e.u k) ∧
  ∀ k, 1 ≤ k → tailCount e.v k + (d.a+d.b) ≤ tailCount d.v k + (e.a+e.b)

theorem comparison (m : Matching d) (n : Matching e) (h : Dominates e d) (l : ℕ) :
    after m.S l ≤ after n.S l ∧
    after n.T l + (d.a+d.b) ≤ after m.T l + (e.a+e.b) := by
  obtain ⟨card,pos,neg⟩ := h
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have t : after n.T l + (d.a+d.b) ≤ after m.T l + (e.a+e.b) := by
      let extra := (e.a+e.b)-(d.a+d.b)
      have le : after n.T l ≤ after m.T l + extra := by
        rw [n.down,m.down]
        apply route_compare e.hv d.hv _ _ _ _ 1 d.pos
        · intro k kl
          by_cases zero : k = 0
          · rw [zero]
            simp only [before,Nat.not_lt_zero,filter_false,card_empty]
            have eq := neg 1 le_rfl
            have all (D : Demands) : tailCount D.v 1 = D.b := by
              simp [tailCount,D.pos]
            rw [all d,all e] at eq
            dsimp [extra]; omega
          have hy := (ih k (by omega)).1
          have x := parts m.S k
          have y := parts n.S k
          rw [m.sc] at x
          rw [n.sc] at y
          dsimp [extra]; omega
        · intro k hk
          have := neg k hk
          dsimp [extra]; omega
      dsimp [extra] at le
      omega
    refine ⟨?_,t⟩
    rw [m.up,n.up]
    apply route_compare d.hu e.hu _ _ _ 0 0 (fun _ => Nat.zero_le _)
    · intro k kl
      have cmp : after n.T k + (d.a+d.b) ≤ after m.T k + (e.a+e.b) := by
        rcases lt_or_eq_of_le (show k ≤ l by omega) with lt|eq
        · exact (ih k lt).2
        · exact eq.symm ▸ t
      have x := parts m.T k
      have y := parts n.T k
      rw [m.tc] at x
      rw [n.tc] at y
      omega
    · intro k hk
      exact pos k hk

end PrescribedSums

/-!
Encoding prescribed sums above and below the central value 2D+1.
Liuning Peng with OpenAI Codex, following the two lists of displacements
in the construction of Chen, Fu, Wang and Zhou.
-/

open Finset
namespace PrescribedSums
private abbrev Bag := Multiset ℕ

private def listBag {a : ℕ} (f : Fin a → ℕ) : Bag := ∑ i, ({f i} : Bag)

lemma list_mem {a : ℕ} {f : Fin a → ℕ} {v : ℕ} :
    v ∈ listBag f ↔ ∃ i, f i = v := by simp [listBag,Multiset.mem_sum,eq_comm]

lemma list_size {a : ℕ} (f : Fin a → ℕ) : (listBag f).card = a := by
  simp [listBag,Multiset.card_sum]

lemma list_sorted (A : Bag) : ∃ a, ∃ f : Fin a → ℕ, Monotone f ∧ listBag f = A := by
  let l := A.sort (· ≤ ·)
  have e : (l : Bag) = A := Multiset.sort_eq A (· ≤ ·)
  refine ⟨l.length,l.get,?_,?_⟩
  · intro i j ij
    rcases ij.eq_or_lt with eq|lt
    · subst j; exact le_rfl
    exact List.pairwise_iff_get.mp (Multiset.pairwise_sort A (· ≤ ·)) i j lt
  · have h := Multiset.sum_map_singleton (l : Bag)
    rw [Multiset.map_coe,Multiset.sum_coe,← List.ofFn_get l,List.map_ofFn,List.sum_ofFn] at h
    simpa [listBag,List.ofFn_get,e,Function.comp_def] using h

lemma list_map {a : ℕ} (f : Fin a → ℕ) (g : ℕ → ℕ) :
    listBag (fun i => g (f i)) = (listBag f).map g := by
  change _ = (Multiset.mapAddMonoidHom g) (listBag f)
  unfold listBag
  rw [map_sum]
  exact sum_congr rfl fun _ _ => (Multiset.map_singleton _ _).symm

private def demands (D : ℕ) (d : Demands) : Bag :=
  listBag (fun i => 2*D+1+d.u i) + listBag (fun j => 2*D+1-d.v j)

theorem represent (D : ℕ) (A : Bag) : ∃ d : Demands, demands D d = A := by
  let hi := A.filter (fun v => 2*D+1 ≤ v)
  let lo := A.filter (fun v => ¬2*D+1 ≤ v)
  obtain ⟨a,u,hu,eu⟩ := list_sorted (hi.map (fun v => v-(2*D+1)))
  obtain ⟨b,v,hv,ev⟩ := list_sorted (lo.map (fun v => 2*D+1-v))
  have pos (i) : 1 ≤ v i := by
    have m : v i ∈ listBag v := list_mem.mpr ⟨i,rfl⟩
    rw [ev] at m
    obtain ⟨w,hw,e⟩ := Multiset.mem_map.mp m
    have := (Multiset.mem_filter.mp hw).2
    omega
  have le : listBag (fun i => 2*D+1+u i) = hi := by
    rw [list_map u (fun w => 2*D+1+w),eu,Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id hi]
    apply Multiset.map_congr rfl
    intro j hj
    have := (Multiset.mem_filter.mp hj).2
    dsimp; omega
  have re : listBag (fun i => 2*D+1-v i) = lo := by
    rw [list_map v (fun w => 2*D+1-w),ev,Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id lo]
    apply Multiset.map_congr rfl
    intro j hj
    have := (Multiset.mem_filter.mp hj).2
    dsimp; omega
  refine ⟨⟨a,b,u,v,hu,hv,pos⟩,?_⟩
  change listBag (fun i => 2*D+1+u i) + listBag (fun i => 2*D+1-v i) = A
  rw [le,re]
  exact Multiset.filter_add_not _ _

private def ge (A : Bag) (k : ℕ) := (A.filter (fun v => k ≤ v)).card

lemma ge_add (A B : Bag) (k) : ge (A+B) k = ge A k + ge B k := by
  simp [ge,Multiset.filter_add]

lemma ge_list {a} (f : Fin a → ℕ) (k) : ge (listBag f) k = tailCount f k := by
  let F : Bag →+ ℕ := { toFun := fun A => ge A k, map_zero' := by simp [ge],
                         map_add' := fun A B => ge_add A B k }
  have one (v : ℕ) : F {v} = if k ≤ v then 1 else 0 := by
    change (Multiset.filter (fun x => k ≤ x) (v ::ₘ 0)).card = _
    rw [Multiset.filter_cons]; split <;> simp
  change F (listBag f) = _
  rw [listBag,map_sum,tailCount,card_filter]
  exact sum_congr rfl fun i _ => one (f i)

lemma demanded_count (D : ℕ) (d : Demands) : (demands D d).card = d.a+d.b := by
  rw [demands,Multiset.card_add,list_size,list_size]

lemma ge_up (D : ℕ) (d : Demands) {k : ℕ} (hk : 1 ≤ k) :
    ge (demands D d) (2*D+1+k) = tailCount d.u k := by
  rw [demands,ge_add,ge_list,ge_list]
  have zero : (univ.filter fun i => 2*D+1+k ≤ 2*D+1-d.v i) = ∅ := by ext; simp; omega
  simp only [tailCount,zero,card_empty,add_zero,Nat.add_le_add_iff_left]

lemma ge_down (D : ℕ) (d : Demands) {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 2*D+1) :
    ge (demands D d) (2*D+2-k) + tailCount d.v k = d.a+d.b := by
  rw [demands,ge_add,ge_list,ge_list]
  have all : (univ.filter fun i => 2*D+2-k ≤ 2*D+1+d.u i) = univ := by ext; simp; omega
  have low : (univ.filter fun i => 2*D+2-k ≤ 2*D+1-d.v i) =
      (univ.filter fun i => ¬k ≤ d.v i) := by ext; simp; omega
  unfold tailCount
  rw [all,card_univ,Fintype.card_fin,low,add_assoc,add_comm (filter _ _).card,
      card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

lemma lower {D k : ℕ} {d : Demands} (h : ∀ v ∈ demands D d, D+k < v) (j) :
    d.v j + k ≤ D := by
  have := h _ (Multiset.mem_add.mpr (Or.inr (list_mem.mpr ⟨j,rfl⟩)) :
    2*D+1-d.v j ∈ demands D d)
  omega

lemma compare_raw {D k : ℕ} {d e : Demands} (pos : ∀ v ∈ demands D e, D+k < v)
    (h : ∀ w, ge (demands D d) w ≤ ge (demands D e) w) : Dominates e d := by
  have size : d.a+d.b ≤ e.a+e.b := by
    rw [← demanded_count D d,← demanded_count D e]
    simpa [ge] using h 0
  refine ⟨size,?_,?_⟩
  · intro j hj
    rw [← ge_up D d hj,← ge_up D e hj]
    exact h _
  · intro j hj
    by_cases js : j ≤ 2*D+1
    · have := ge_down D d hj js
      have := ge_down D e hj js
      have := h (2*D+2-j)
      omega
    · have z : (univ.filter fun i => j ≤ e.v i) = ∅ := by
        ext i
        have := lower pos i
        simp; omega
      rw [tailCount,z,card_empty]
      omega
end PrescribedSums

/-!
Finite tail order and truncation of the set of virtual labels.
Liuning Peng with OpenAI Codex. See PrescribedSums.md for the argument
and the source in Chen, Fu, Wang and Zhou.
-/
open Finset
namespace PrescribedSums
private abbrev Indices := Finset ℕ

private def Beyond (X Y : Indices) : Prop := ∀ k, after X k ≤ after Y k

lemma Beyond.size {X Y : Indices} (h : Beyond X Y) : X.card ≤ Y.card := by
  simpa [after] using h 0

lemma Beyond.trans {X Y Z : Indices} (u : Beyond X Y) (v : Beyond Y Z) : Beyond X Z :=
  fun k => (u k).trans (v k)

private def total (S : Indices) := ∑ i ∈ S, i

lemma above_sum {S : Indices} {M : ℕ} (h : ∀ i ∈ S, i < M) :
    (∑ k ∈ range M, after S k) = total S + S.card := by
  simp only [after,card_filter]
  rw [sum_comm]
  have e (i) (hi : i ∈ S) :
      (∑ k ∈ range M, if k ≤ i then 1 else 0) = i+1 := by
    rw [← card_filter,show (range M).filter (· ≤ i) = range (i+1) by
      ext x; have := h i hi; simp; omega,card_range]
  rw [sum_congr rfl e,sum_add_distrib]
  simp [total]

lemma strict_total {S T : Indices} (h : Beyond S T) (ne : S ≠ T) :
    total S + S.card < total T + T.card := by
  have ex : ∃ k, after S k < after T k := by
    by_contra! bad
    exact ne (ext_after (fun k => le_antisymm (h k) (bad k)))
  obtain ⟨k,hk⟩ := ex
  let M := total S + total T + k + 1
  have left (A : Indices) (i) (hi : i ∈ A) : i ≤ total A :=
    single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
  have u (i) (hi : i ∈ S) : i < M := by have := left _ _ hi; unfold M; omega
  have v (i) (hi : i ∈ T) : i < M := by have := left _ _ hi; unfold M; omega
  rw [← above_sum u, ← above_sum v]
  exact sum_lt_sum (fun k _ => h k) ⟨k,mem_range.mpr (by unfold M; omega),hk⟩

lemma truncate_dominating {X Y : Indices} {cap : ℕ}
    (h : Beyond X Y) (cx : X.card ≤ cap) (cy : cap ≤ Y.card) :
    ∃ Z : Indices, Z ⊆ Y ∧ Z.card = cap ∧ Beyond X Z := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases cy.eq_or_lt with e|lt
    · exact ⟨Y,Subset.refl _,e.symm,h⟩
    have pos := card_pos.mp (show 0 < Y.card by omega)
    let u := Y.min' pos
    have mem : u ∈ Y := min'_mem Y pos
    have size := card_erase_of_mem mem
    have dom : Beyond X (Y.erase u) := by
      intro k
      rcases le_or_gt k u with ku|uk
      · have e : (Y.erase u).filter (k ≤ ·) = Y.erase u := by
          apply filter_true_of_mem
          intro i hi
          exact ku.trans (min'_le Y i (mem_erase.mp hi).2)
        rw [after,after,e]
        have := card_filter_le X (k ≤ ·)
        omega
      · have e : (Y.erase u).filter (k ≤ ·) = Y.filter (k ≤ ·) := by
          ext i; simp; grind
        rw [after,after,e]; exact h k
    obtain ⟨Z,hz,sz,dz⟩ := ih _ (erase_ssubset mem) dom (by omega)
    exact ⟨Z,hz.trans (erase_subset _ _),sz,dz⟩

private def labels (D : ℕ) (V : Indices) : Bag :=
  ∑ i ∈ V, ({D+1+i} : Bag)

lemma labels_card (D : ℕ) (V : Indices) : (labels D V).card = V.card := by
  simp [labels,Multiset.card_sum]
lemma labels_sum (D : ℕ) (V : Indices) : (labels D V).sum = (D+1)*V.card + total V := by
  simp only [labels,Multiset.sum_sum,Multiset.sum_singleton]
  rw [sum_add_distrib]; simp [total,mul_comm]
lemma labels_tail (D : ℕ) (V : Indices) (w : ℕ) :
    ge (labels D V) w = after V (w-(D+1)) := by
  let F : Bag →+ ℕ :=
    { toFun := fun A => ge A w
      map_zero' := by simp [ge]
      map_add' := fun A B => ge_add A B w }
  have one (v : ℕ) : F {v} = if w ≤ v then 1 else 0 := by
    change (Multiset.filter (fun x => w ≤ x) (v ::ₘ 0)).card = _
    rw [Multiset.filter_cons]; split <;> simp
  change F (labels D V) = _
  rw [labels,map_sum,after,card_filter]
  apply sum_congr rfl
  intro i _
  rw [one]
  split_ifs <;> omega

lemma weight_growth {V W : Indices} (D k : ℕ) (h : Beyond V W)
    (vl : ∀ i ∈ V, k ≤ i) (wl : ∀ i ∈ W, k ≤ i) :
    (labels D V).sum + (D+1+k)*W.card ≤ (labels D W).sum + (D+1+k)*V.card := by
  have layer (S : Indices) (hs : ∀ i ∈ S, k ≤ i) :
      ∑ i ∈ range k, after S i = k*S.card := by
    calc
      _ = ∑ _i ∈ range k, S.card := by
        apply sum_congr rfl
        intro i hi
        unfold after
        rw [filter_true_of_mem (fun j hj => (mem_range.mp hi).le.trans (hs j hj))]
      _ = _ := by simp
  let M := total V + total W + 1
  have bound (S : Indices) (i) (hi : i ∈ S) : i ≤ total S :=
    single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
  have va (i) (hi : i ∈ V) : i < k+1+M := by have := bound _ _ hi; unfold M; omega
  have wa (i) (hi : i ∈ W) : i < k+1+M := by have := bound _ _ hi; unfold M; omega
  have e := above_sum va
  have f := above_sum wa
  rw [sum_range_add,sum_range_succ,layer V vl] at e
  rw [sum_range_add,sum_range_succ,layer W wl] at f
  have vk : after V k = V.card := by unfold after; rw [filter_true_of_mem vl]
  have wk : after W k = W.card := by unfold after; rw [filter_true_of_mem wl]
  have le : (∑ i ∈ range M, after V (k+1+i)) ≤ ∑ i ∈ range M, after W (k+1+i) :=
    sum_le_sum fun _ _ => h _
  rw [labels_sum,labels_sum]
  nlinarith only [e,f,vk,wk,le]

end PrescribedSums

/-!
Maximal postfixed sets of auxiliary labels. The output at the maximum
must be fixed, unless it exceeds a specific cardinality bound.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou (2005).
-/
open Finset
namespace PrescribedSums

private structure Problem where
  D : ℕ
  k : ℕ
  A : Bag
  count : A.card = k
  large : ∀ v ∈ A, D+k < v
  space : k < D
  room : 2*A.sum < (D+k)*(D+k+1)

namespace Problem
variable (p : Problem) (V W : Indices)

private noncomputable def data : Demands := (represent p.D (p.A + labels p.D V)).choose

lemma realize : demands p.D (p.data V) = p.A + labels p.D V :=
  (represent p.D _).choose_spec

lemma size : (p.data V).a + (p.data V).b = p.k + V.card := by
  rw [← demanded_count p.D (p.data V),p.realize,Multiset.card_add,labels_card,p.count]

private def valid (V : Indices) (k : ℕ) := ∀ i ∈ V, k ≤ i

lemma lower_input (h : valid V p.k) :
    ∀ w ∈ demands p.D (p.data V), p.D+p.k < w := by
  rw [p.realize]
  intro w hw
  rcases Multiset.mem_add.mp hw with ha|hb
  · exact p.large w ha
  · obtain ⟨i,hi,eq⟩ := Multiset.mem_sum.mp hb
    have := Multiset.mem_singleton.mp eq
    have := h i hi
    omega

private noncomputable def resp : Matching (p.data V) := solve _
private noncomputable def output : Indices := (p.resp V).S.filter (p.k ≤ ·)

lemma valid_output : valid (p.output V) p.k := fun _ hi => (mem_filter.mp hi).2

lemma response_card : (p.output V).card = after (p.resp V).S p.k := rfl

lemma compare (vw : Beyond V W) (hw : valid W p.k) : Beyond (p.output V) (p.output W) := by
  have dom : Dominates (p.data W) (p.data V) := by
    apply compare_raw (p.lower_input W hw)
    intro x
    rw [p.realize,p.realize,ge_add,ge_add,labels_tail,labels_tail]
    exact Nat.add_le_add_left (vw _) _
  intro l
  have e (Z : Indices) : after (p.output Z) l = after (p.resp Z).S (max p.k l) := by
    simp only [after,output,filter_filter,max_le_iff]
  rw [e,e]
  exact (comparison (p.resp V) (p.resp W) dom _).1

lemma bounded (cap : p.k + V.card < p.D) (small : V ⊆ range (p.A.sum+1)) :
    p.output V ⊆ range (p.A.sum+1) := by
  intro i hi
  have m := (mem_filter.mp hi).1
  rw [(p.resp V).up] at m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  have e := slot_le (p.resp V).T j.val
  rw [(p.resp V).tc] at e
  have sz := p.size V
  have high : 2*p.D+1+(p.data V).u j ∈ demands p.D (p.data V) :=
    Multiset.mem_add.mpr (Or.inl (list_mem.mpr ⟨j,rfl⟩))
  rw [p.realize] at high
  rw [mem_range]
  rcases Multiset.mem_add.mp high with ha|hb
  · obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem ha
    have f := congrArg Multiset.sum hR
    rw [Multiset.sum_cons] at f
    omega
  · obtain ⟨k,hk,eq⟩ := Multiset.mem_sum.mp hb
    have := Multiset.mem_singleton.mp eq
    have := mem_range.mp (small hk)
    omega

private structure Good : Prop where
  high : valid V p.k
  bounded : V ⊆ range (p.A.sum+1)
  space : p.k + V.card < p.D
  grows : Beyond V (p.output V)

lemma maximal :
    ∃ V, p.Good V ∧ (p.output V = V ∨
      (p.k + V.card + 1 = p.D ∧ V.card < (p.output V).card)) := by
  classical
  let S := (range (p.A.sum+1)).powerset.filter fun Z => p.Good Z
  have empty : p.Good ∅ := by
    refine ⟨fun _ hi => by simp at hi,empty_subset _,by simpa using p.space,?_⟩
    intro k
    simp [after]
  have ne : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr empty.bounded,empty⟩⟩
  obtain ⟨V,hv,best⟩ := exists_max_image S (fun Z => total Z + Z.card) ne
  have good := (mem_filter.mp hv).2
  have cap := good.space
  have grow := good.grows
  have bound := p.bounded V cap good.bounded
  have fixed (Z : Indices) (sub : Z ⊆ p.output V) (space : p.k + Z.card < p.D)
      (le : Beyond V Z) : Z = V := by
    have high : valid Z p.k := fun i hi => p.valid_output V i (sub hi)
    have post : Beyond Z (p.output Z) := by
      refine Beyond.trans ?_ (p.compare V Z le high)
      exact fun k => card_le_card (filter_subset_filter _ sub)
    have hZ : p.Good Z := ⟨high,sub.trans bound,space,post⟩
    have m := best Z (mem_filter.mpr ⟨mem_powerset.mpr hZ.bounded,hZ⟩)
    exact (by_contra fun neq => (not_lt_of_ge m) (strict_total le (Ne.symm neq)))
  refine ⟨V,good,?_⟩
  by_cases eq : p.k + (p.output V).card < p.D
  · exact .inl (fixed _ (Subset.refl _) eq grow)
  obtain ⟨Z,sz,card,dom⟩ := truncate_dominating (cap:=p.D-p.k-1) grow (by omega) (by omega)
  have := fixed Z sz (by omega) dom
  subst Z
  exact .inr ⟨by omega,by omega⟩
end Problem
end PrescribedSums

/-!
Actual coordinates of the simultaneous matching, after adjoining a
postfixed set of virtual labels. Liuning Peng with OpenAI Codex.
-/
namespace PrescribedSums.Problem
open Finset
variable (p : Problem) (V : Indices)

private abbrev I := Fin (p.data V).a ⊕ Fin (p.data V).b

private noncomputable def x (i : p.I V) : ℕ :=
  Sum.elim (fun j => slot (p.resp V).T j.val)
    (fun j => slot (p.resp V).S j.val + (p.data V).v j) i

private noncomputable def y (i : p.I V) : ℕ :=
  Sum.elim (fun j => slot (p.resp V).T j.val + (p.data V).u j)
    (fun j => slot (p.resp V).S j.val) i

lemma incX (j : Fin (p.data V).b) : p.x V (.inr j) ∈ (p.resp V).T := by
  rw [(p.resp V).down]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma incY (j : Fin (p.data V).a) : p.y V (.inl j) ∈ (p.resp V).S := by
  rw [(p.resp V).up]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma injX : Function.Injective (p.x V) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Fin.ext ((slot_strict _).injective e))
  · exact ((slot_spec _ _).2.1 (e.symm ▸ p.incX V j)).elim
  · exact ((slot_spec _ _).2.1 (e ▸ p.incX V i)).elim
  · exact congrArg Sum.inr ((start_strict (p.data V).hv _).injective e)

lemma injY : Function.Injective (p.y V) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl ((start_strict (p.data V).hu _).injective e)
  · exact ((slot_spec _ _).2.1 (e ▸ p.incY V i)).elim
  · exact ((slot_spec _ _).2.1 (e.symm ▸ p.incY V j)).elim
  · exact congrArg Sum.inr (Fin.ext ((slot_strict _).injective e))

lemma reverse_bound (g : p.Good V) (i : Fin (p.data V).b) :
    p.y V (.inr i) + (p.output V).card < p.k + V.card := by
  have grow := g.grows.size
  have h := parts (p.resp V).S p.k
  rw [(p.resp V).sc,← p.response_card] at h
  have sz := p.size V
  have real : slot (p.resp V).S i.val < p.k :=
    (earlier _ _ _).mpr (by omega)
  have le : before (p.resp V).S (slot (p.resp V).S i.val) ≤ before (p.resp V).S p.k :=
    card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans real⟩)
  have eq := slots (p.resp V).S (slot (p.resp V).S i.val)
  rw [(slot_spec _ _).1] at eq
  change slot (p.resp V).S i.val + _ < _
  omega

lemma boundX (g : p.Good V) (i : p.I V) :
    p.x V i < p.D ∧ ((V.card < (p.output V).card) → p.x V i + 1 < p.D) := by
  have sp := g.space
  rcases i with i|i
  · change slot (p.resp V).T i.val < _ ∧ (_ → slot (p.resp V).T i.val + 1 < _)
    have h := slot_le (p.resp V).T i.val
    rw [(p.resp V).tc] at h
    have := p.size V
    omega
  · change p.y V (.inr i) + (p.data V).v i < p.D ∧
      (_ → p.y V (.inr i) + (p.data V).v i + 1 < p.D)
    have := p.reverse_bound V g i
    have := g.grows.size
    have := lower (p.lower_input V g.high) i
    omega

private noncomputable def lowPos := univ.image (p.x V)
private noncomputable def highPos := univ.image (p.y V)
private noncomputable def real := (p.highPos V).filter (· < p.k)

lemma high_cut (g : p.Good V) :
    (p.highPos V).filter (p.k ≤ ·) = p.output V := by
  ext i
  simp only [highPos,mem_filter,mem_image,mem_univ,true_and,output]
  constructor
  · rintro ⟨⟨j,rfl⟩,hk⟩
    rcases j with j|j
    · exact ⟨p.incY V j,hk⟩
    · have := p.reverse_bound V g j
      have := g.grows.size
      omega
  · rintro ⟨hi,hk⟩
    rw [(p.resp V).up] at hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨⟨.inl j,rfl⟩,hk⟩

lemma low_size : (p.lowPos V).card = p.k + V.card := by
  simp only [lowPos,card_image_of_injective _ (p.injX V),card_univ,I,Fintype.card_sum,Fintype.card_fin,p.size]

lemma real_size (g : p.Good V) :
    (p.real V).card + (p.output V).card = p.k + V.card := by
  have e := parts (p.highPos V) p.k
  rw [after,p.high_cut V g] at e
  change _ = _ at e
  have edge : (p.highPos V).card = p.k+V.card := by
    simp only [highPos,card_image_of_injective _ (p.injY V),card_univ,I,Fintype.card_sum,Fintype.card_fin,p.size]
  exact e.trans edge

lemma real_sub : p.real V ⊆ range p.k :=
  fun _ h => mem_range.mpr (mem_filter.mp h).2

lemma cover_high (g : p.Good V) {M : Type} [AddCommMonoid M] (F : ℕ → M) :
    (∑ i, F (p.y V i)) =
      (∑ i ∈ p.real V, F i) + ∑ i ∈ p.output V, F i := by
  rw [← sum_image (f:=F) (g:=p.y V) (p.injY V).injOn]
  have eq := sum_filter_add_sum_filter_not (p.highPos V) (· < p.k) F
  simp only [not_lt,p.high_cut V g] at eq
  exact eq.symm

lemma wants (g : p.Good V) :
    (∑ i, ({p.D-p.x V i + (p.D+1+p.y V i)} : Bag)) = p.A + labels p.D V := by
  rw [← p.realize V,demands,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    have := (p.boundX V g (.inl i)).1
    change ({p.D-slot (p.resp V).T i.val + (p.D+1+
      (slot (p.resp V).T i.val + (p.data V).u i))} : Bag) = _
    change slot (p.resp V).T i.val < p.D at this
    congr 1
    dsimp only
    omega
  · apply sum_congr rfl
    intro i _
    have := (p.boundX V g (.inr i)).1
    change slot (p.resp V).S i.val + (p.data V).v i < p.D at this
    change ({p.D-(slot (p.resp V).S i.val + (p.data V).v i) +
      (p.D+1+slot (p.resp V).S i.val)} : Bag) = _
    congr 1
    dsimp only
    omega
end PrescribedSums.Problem

/-!
The virtual demands close. Liuning Peng with OpenAI Codex.
A maximal postfixed set cannot overflow the available low labels.
-/
open Finset
namespace PrescribedSums.Problem
variable (p : Problem) (V : Indices)

lemma totals (g : p.Good V) :
    (∑ i ∈ p.lowPos V, (p.D-i)) + (labels p.D (p.real V)).sum +
      (labels p.D (p.output V)).sum = p.A.sum + (labels p.D V).sum := by
  have h := congrArg Multiset.sum (p.wants V g)
  simp only [Multiset.sum_sum,Multiset.sum_singleton,Multiset.sum_add] at h
  rw [sum_add_distrib,p.cover_high V g (fun i => p.D+1+i)] at h
  unfold lowPos
  rw [sum_image (p.injX V).injOn,add_assoc]
  simp only [labels,Multiset.sum_sum,Multiset.sum_singleton] at h ⊢
  exact h

lemma full_left (D : ℕ) (pos : 0 < D) :
    2 * ((∑ i ∈ range (D-1), (D-i))+1) = D*(D+1) := by
  have e : (∑ i ∈ range D, (D-i)) + ∑ i ∈ range D, i = D*D := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range D, D := sum_congr rfl fun i hi => Nat.sub_add_cancel (mem_range.mp hi).le
      _ = D*D := by simp
  have w : ∑ i ∈ range D, (D-i) = (∑ i ∈ range (D-1), (D-i))+1 := by
    conv_lhs => arg 1; rw [show D=D-1+1 by omega]
    rw [sum_range_succ,show D-(D-1)=1 by omega]
  have e' := sum_range_id_mul_two D
  have h : D*(D-1)+D = D*D := by rw [← Nat.mul_succ]; congr 1; omega
  nlinarith only [w,h,e,e']

lemma full_right (D k : ℕ) :
    2*(labels D (range k)).sum + D*(D+1) = (D+k)*(D+k+1) := by
  rw [labels_sum,card_range,total]
  have e := sum_range_id_mul_two k
  have h : k*(k-1)+k = k*k := by
    cases k with
    | zero => simp
    | succ k => rw [← Nat.mul_succ]; simp
  nlinarith only [e,h]

lemma missing (S : Indices) (h : S ⊆ range p.k) :
    (labels p.D (range p.k)).sum ≤
      (labels p.D S).sum + (p.D+p.k)*(p.k-S.card) := by
  have e : (labels p.D (range p.k)).sum =
      (labels p.D S).sum + ∑ i ∈ range p.k \ S, (p.D+1+i) := by
    simp only [labels,Multiset.sum_sum,Multiset.sum_singleton]
    symm; rw [add_comm,sum_sdiff h]
  rw [e]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range p.k \ S, (p.D+p.k) := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp (mem_sdiff.mp hi).1
      omega
    _ = _ := by
      have z := card_sdiff_add_card_eq_card h
      rw [card_range] at z
      rw [sum_const,smul_eq_mul,mul_comm]
      congr 1; omega

lemma no_overflow (g : p.Good V) (full : p.k + V.card + 1 = p.D)
    (more : V.card < (p.output V).card) : False := by
  have low : p.lowPos V = range (p.D-1) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      have := (p.boundX V g j).2 more
      rw [mem_range]; omega
    · rw [card_range,p.low_size]; omega
  have sum := p.totals V g
  rw [low] at sum
  have grow := weight_growth p.D p.k g.grows g.high (p.valid_output V)
  have left := full_left p.D (by omega)
  have right := full_right p.D p.k
  have miss := p.missing _ (p.real_sub V)
  have eq := p.real_size V g
  have e : (p.D+p.k)*(p.k-(p.real V).card) + (p.D+p.k)*V.card =
      (p.D+p.k)*(p.output V).card := by
    rw [← Nat.mul_add]; congr 1; omega
  have room := p.room
  nlinarith only [sum,grow,left,right,miss,e,more,room]

theorem closed : ∃ V, p.Good V ∧ p.output V = V := by
  obtain ⟨V,g,f|⟨e,h⟩⟩ := p.maximal
  · exact ⟨V,g,f⟩
  · exact (p.no_overflow V g e h).elim

lemma complete_high (g : p.Good V) (fix : p.output V = V) : p.real V = range p.k := by
  have e := p.real_size V g
  rw [fix] at e
  exact eq_of_subset_of_card_le (p.real_sub V) (by rw [card_range]; omega)

end PrescribedSums.Problem

/-!
Equal sums before fixing cardinalities. Liuning Peng, with OpenAI Codex.
Pairing high values with their complements follows the discussion by
@Alex-Bouchet on the Left to Solve parent board, note 3261366.
Even targets allow a further descent by folding the half-sum packets.
-/
open Finset
namespace PositiveBlocks
private abbrev Bag := Multiset ℕ

private inductive Pack (c : ℕ) : Bag → Prop
  | empty : Pack c 0
  | cons {B R : Bag} : B.sum = c → Pack c R → Pack c (B+R)

variable {c m n K : ℕ} {X Y : Bag}

theorem Pack.single (h : X.sum = c) : Pack c X := by
  simpa using (Pack.cons h Pack.empty)

theorem Pack.add (x : Pack c X) (y : Pack c Y) : Pack c (X+Y) := by
  induction x with
  | empty => simpa using y
  | cons h _ ih => rw [add_assoc]; exact .cons h ih

theorem Pack.copies (x : Pack c X) (r : ℕ) : Pack c (r • X) := by
  induction r with
  | zero => simpa using (Pack.empty (c:=c))
  | succ r ih => rw [succ_nsmul]; exact ih.add x

theorem Pack.batch {α : Type} (s : Finset α) (f : α → Bag) (h : ∀ i ∈ s, Pack c (f i)) :
    Pack c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .empty
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Pack.divides (x : Pack c X) : c ∣ X.sum := by
  induction x with
  | empty => simp
  | cons h _ ih => rw [Multiset.sum_add,h]; exact dvd_add (dvd_refl _) ih

theorem Pack.index (x : Pack c X) (pos : 0 < c) (tot : X.sum = c*m) :
    ∃ B : Fin m → Bag, (∀ i, (B i).sum = c) ∧ ∑ i, B i = X := by
  induction x generalizing m with
  | empty =>
    have me : m = 0 := by simp [pos.ne'] at tot; exact tot
    subst m
    exact ⟨fun _ => 0,fun i => Fin.elim0 i,by simp⟩
  | @cons B R h _ ih =>
    rw [Multiset.sum_add,h] at tot
    cases m with
    | zero => simp at tot; omega
    | succ m =>
      rw [Nat.mul_succ] at tot
      obtain ⟨f,hf,e⟩ := ih (m:=m) (by omega)
      refine ⟨Fin.cons B f,?_,?_⟩
      · intro i
        exact Fin.cases (by simpa using h) (fun j => by simpa using hf j) i
      · rw [Fin.sum_univ_succ]; simp [e]

theorem Pack.fold (pos : 0 < c) (x : Pack c X) (h : c+c ∣ X.sum) : Pack (c+c) X := by
  obtain ⟨r,hr⟩ := h
  induction r generalizing X with
  | zero =>
    cases x with
    | empty => exact .empty
    | cons hx _ => rw [Multiset.sum_add,hx,mul_zero] at hr; omega
  | succ r ih =>
    rw [Nat.mul_succ] at hr
    cases x with
    | empty => simp at hr; omega
    | @cons B R hb rest =>
      rw [Multiset.sum_add,hb] at hr
      cases rest with
      | empty => simp at hr; omega
      | @cons D T hd rem =>
        rw [Multiset.sum_add,hd] at hr
        rw [← add_assoc]
        exact .cons (by rw [Multiset.sum_add,hb,hd]) (ih rem (by omega))

private def band (k : ℕ) (y : ℕ → ℕ) : Bag :=
  ∑ i ∈ range k, Multiset.replicate (y (i+1)) (i+1)

private def Down (k : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → y j ≤ y i

private def Core (c : ℕ) : Prop :=
  ∀ k : ℕ, 2*k < c → ∀ y : ℕ → ℕ, Down k y → c ∣ (band k y).sum → Pack c (band k y)

private def All (c : ℕ) : Prop :=
  ∀ y : ℕ → ℕ, Down c y → c ∣ (band c y).sum → Pack c (band c y)

lemma truncate {k l : ℕ} (y : ℕ → ℕ) (kl : k ≤ l) :
    ∃ z, (Down k y → Down l z) ∧ band l z = band k y := by
  let z := fun i => if i ≤ k then y i else 0
  refine ⟨z,?_,?_⟩
  · intro hy i j hi ij _
    dsimp [z]
    split_ifs <;> first | omega | exact hy i j hi ij (by omega)
  · unfold band
    rw [← sum_subset (range_mono kl) (f := fun i => Multiset.replicate (z (i+1)) (i+1)) (by
      intro i _ ni
      simp only [mem_range] at ni
      simp [z,show ¬ i+1 ≤ k by omega])]
    exact sum_congr rfl fun i hi => by simp [z,show i+1 ≤ k from mem_range.mp hi]

lemma All.small (h : All c) (hk : K ≤ c) (y : ℕ → ℕ) (hy : Down K y)
    (dv : c ∣ (band K y).sum) : Pack c (band K y) := by
  obtain ⟨z,d,e⟩ := truncate y hk
  rw [← e] at dv ⊢
  exact h z (d hy) dv

lemma paired {k : ℕ} (y : ℕ → ℕ) (hy : Down c y) (hc : 2*k < c) :
    ∃ (z : ℕ → ℕ) (B : Bag), Down k z ∧ Pack c B ∧
      band c y = band k z + (∑ i ∈ range (c-1-k-k),
        Multiset.replicate (y (k+i+1)) (k+i+1)) + B := by
  let z := fun i => y i - y (c-i)
  let f := fun i => Multiset.replicate (y (c-(i+1))) (i+1) +
    Multiset.replicate (y (c-(i+1))) (c-(i+1))
  let R := Multiset.replicate (y c) c
  refine ⟨z,(∑ i ∈ range k, f i) + R,?_,?_,?_⟩
  · intro i j hi ij jk
    have a := hy i j hi ij (by omega)
    have b := hy (c-j) (c-i) (by omega) (by omega) (by omega)
    unfold z; omega
  · apply Pack.add
    · apply Pack.batch
      intro i hi
      have := mem_range.mp hi
      have e : Pack c (({i+1} : Bag) + {c-(i+1)}) :=
        .single (by rw [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton]; omega)
      simpa only [nsmul_add,Multiset.nsmul_singleton] using e.copies (y (c-(i+1)))
    · simpa only [Multiset.nsmul_singleton] using
        (Pack.single (X:=({c} : Bag)) (c:=c) (by simp)).copies (y c)
  · let g := fun i => Multiset.replicate (y (i+1)) (i+1)
    have eq : band c y = (∑ i ∈ range k, g i) +
        (∑ i ∈ range (c-1-k-k), g (k+i)) +
        (∑ i ∈ range k, g (c-1-k+i)) + R := by
      have ac : c = ((k+(c-1-k-k))+k)+1 := by omega
      change ∑ i ∈ range c, g i = _
      conv_lhs => rw [ac, sum_range_succ, sum_range_add, sum_range_add]
      rw [show k+(c-1-k-k) = c-1-k by omega,show c-1-k+k = c-1 by omega]
      simp only [g,show c-1+1 = c by omega,R]
    have both : (∑ i ∈ range k, g i) + (∑ i ∈ range k, g (c-1-k+i)) =
        band k z + (∑ i ∈ range k, f i) := by
      rw [← sum_range_reflect (fun i => g (c-1-k+i)) k]
      unfold band
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      have le := hy (i+1) (c-(i+1)) (by omega) (by omega) (by omega)
      unfold f g z
      rw [show c-1-k+(k-1-i)+1 = c-(i+1) by omega,← add_assoc,
        ← Multiset.replicate_add,Nat.sub_add_cancel le]
    rw [eq]
    change _ = band k z + (∑ i ∈ range (c-1-k-k), g (k+i)) + _
    conv_lhs => rw [add_right_comm (∑ i ∈ range k, g i),both]
    ac_rfl

theorem odd_target {d : ℕ} (h : Core (2*d+1)) : All (2*d+1) := by
  intro y hy dv
  obtain ⟨z,B,hz,hB,e⟩ := paired (k:=d) y hy (by omega)
  rw [show 2*d+1-1-d-d = 0 by omega,range_zero,sum_empty,add_zero] at e
  rw [e] at dv ⊢
  rw [Multiset.sum_add] at dv
  exact (h d (by omega) z hz ((Nat.dvd_add_iff_left hB.divides).mpr dv)).add hB

theorem even_target {d : ℕ} (hd : 0 < d) (h : All d) : All (d+d) := by
  intro y hy dv
  obtain ⟨z,B,hz,hB,e⟩ := paired (k:=d-1) y hy (by omega)
  rw [show d+d-1-(d-1)-(d-1) = 1 by omega,sum_range_one,Nat.add_zero,
    Nat.sub_add_cancel hd] at e
  rw [e] at dv ⊢
  rw [Multiset.sum_add] at dv
  have all := (Nat.dvd_add_iff_left hB.divides).mpr dv
  have mid : Pack d (Multiset.replicate (y d) d) := by
    simpa only [Multiset.nsmul_singleton] using
      (Pack.single (X:=({d} : Bag)) (c:=d) (by simp)).copies (y d)
  have half := dvd_trans (dvd_add (dvd_refl d) (dvd_refl d)) all
  rw [Multiset.sum_add] at half
  have fine := h.small (Nat.sub_le d 1) z hz ((Nat.dvd_add_iff_left mid.divides).mpr half)
  exact ((fine.add mid).fold hd all).add hB

theorem powers (c : ℕ) (pos : 0 < c) (h : All c) (j : ℕ) :
    All (2^j*c) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hp : 0 < 2^j*c := Nat.mul_pos (pow_pos (by omega) j) pos
    rw [pow_succ',mul_assoc,two_mul]
    exact even_target hp ih

theorem core_equiv : (∀ d : ℕ, Core (2*d+1)) ↔ (∀ c : ℕ, 0 < c → All c) := by
  constructor
  · intro odd c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro pos
      rcases show c = c/2+c/2 ∨ c = 2*(c/2)+1 by omega with e|e
      · exact e.symm ▸ even_target (d:=c/2) (by omega) (ih _ (by omega) (by omega))
      · exact e.symm ▸ odd_target (odd (c/2))
  · intro h d k hk y hy dv
    exact (h (2*d+1) (by omega)).small (by omega) y hy dv

theorem unit : All 1 := by
  apply odd_target (d:=0)
  intro k hk y _ _
  have : k = 0 := by omega
  subst k
  simp [band]
  exact .empty

theorem dyadic (j : ℕ) : All (2^j) := by simpa using powers 1 (by omega) unit j

end PositiveBlocks

/-!
Moving between positive partitions and Denewade's exact multiplicities.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks

variable {n K m c : ℕ}

lemma split (K : ℕ) (y : ℕ → ℕ) :
    countMultiset K y = band K y + Multiset.replicate (y 0) 0 := by
  rw [countMultiset,sum_range_succ']; rfl

lemma mass_total (K : ℕ) (y : ℕ → ℕ) :
    (band K y).card + y 0 = ∑ i ∈ range (K+1), y i := by
  simp only [band,Multiset.card_sum,Multiset.card_replicate,sum_range_succ' y]

lemma weight_total (K : ℕ) (y : ℕ → ℕ) :
    (band K y).sum = ∑ i ∈ range (K+1), i*y i := by
  rw [sum_range_succ']
  simp only [zero_mul, add_zero,band,Multiset.sum_sum,Multiset.sum_replicate,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma band_mem {v : ℕ} {y : ℕ → ℕ} (h : v ∈ band K y) : 1 ≤ v ∧ v ≤ K := by
  obtain ⟨i,hi,e⟩ := Multiset.mem_sum.mp h
  have := mem_range.mp hi
  have := (Multiset.mem_replicate.mp e).2
  omega

lemma row_length (s : Bag) (hs : ∀ v ∈ s, 1 ≤ v) :
    s.card ≤ s.sum ∧ 2*s.card ≤ s.sum + s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v s ih =>
    have h := hs v (by simp)
    have e := ih (fun i hi => hs i (by simp [hi]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split_ifs <;> omega

lemma band_ones (hK : 1 ≤ K) (y : ℕ → ℕ) : (band K y).count 1 = y 1 := by
  let L : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.count 1
      map_zero' := by simp
      map_add' := by intros; simp }
  have rep (i) : L (Multiset.replicate (y (i+1)) (i+1)) =
      if i+1 = 1 then y (i+1) else 0 := Multiset.count_replicate 1 (i+1) _
  change L (band K y) = _
  simp only [band,map_sum,rep,Nat.succ.injEq,sum_ite_eq',mem_range,if_pos (show 0 < K from hK)]

theorem complete (h : All c) (hK : 1 ≤ K) (hk : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (room : c ≤ n ∨ c + y 1 ≤ 2*n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (weight_total K y).trans wt
  obtain ⟨f,hf,ef⟩ := (h.small hk y down (dvd_of_mul_right_eq m w.symm)).index (by omega) w
  have entry (i) (v) (hv : v ∈ f i) : 1 ≤ v ∧ v ≤ K := by
    apply band_mem (y:=y)
    rw [← ef]
    exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
  have size (i) : (f i).card ≤ n := by
    have e := row_length (f i) (fun v hv => (entry i v hv).1)
    have hle : f i ≤ band K y := by
      rw [← ef]
      exact single_le_sum (f:=f) (fun _ _ => Multiset.zero_le _) (mem_univ i)
    have h1 := Multiset.count_le_of_le 1 hle
    rw [band_ones hK] at h1
    have := hf i
    omega
  let z := fun i => n-(f i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← ef,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    have := (mass_total K y).trans mass
    omega
  refine ⟨fun i => f i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with h|h
    · exact (entry i v h).2
    · have := (Multiset.mem_replicate.mp h).2
      omega
  · simp [Multiset.sum_replicate,hf]
  · rw [sum_add_distrib,ef,Fill.pool,total,split]

theorem powers_of_two (j : ℕ) (hK : 1 ≤ K) (hk : K ≤ 2^j) (y : ℕ → ℕ)
    (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = 2^j*m)
    (room : 2^j ≤ n ∨ 2^j + y 1 ≤ 2*n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K (2^j) (B i)) ∧
      ∑ i, B i = countMultiset K y := complete (dyadic j) hK hk y hy mass wt room

end PositiveBlocks

/-!
The odd target reduction is reversible for the whole c ≤ n subproblem.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks

private def LongRows : Prop :=
  ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → c ≤ n →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
    ∑ v ∈ range (K+1), y v = n*m →
    ∑ v ∈ range (K+1), v*y v = c*m →
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y

private def strip : Bag →+ Bag :=
  { toFun := Multiset.filter (fun v => 0 < v)
    map_zero' := by simp
    map_add' := by intros; simp }

lemma strip_sum (s : Bag) : (strip s).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add,map_add,Multiset.sum_add,Multiset.sum_add,ih]
    have e : strip {i} = if 0 < i then {i} else 0 := by
      change Multiset.filter (fun j => 0 < j) (i ::ₘ 0) = _
      rw [Multiset.filter_cons]; simp
    rw [e]
    cases i <;> simp

lemma strip_keep (s : Bag) (h : ∀ v ∈ s, 0 < v) : strip s = s := by
  change Multiset.filter _ _ = _
  exact Multiset.filter_eq_self.mpr h

theorem long_iff_odd : LongRows ↔ ∀ d : ℕ, Core (2*d+1) := by
  rw [core_equiv]
  constructor
  · intro h c hc y hy hd
    obtain ⟨m,hm⟩ := hd
    by_cases mz : m = 0
    · have e := (row_length (band c y) (fun v hv => (band_mem hv).1)).1
      rw [mz,mul_zero] at hm
      rw [Multiset.card_eq_zero.mp (show (band c y).card = 0 by omega)]
      exact Pack.empty
    let n := (band c y).card + y 1 + c + 2
    let z (i : ℕ) := if i = 0 then n*m - (band c y).card else y i
    have zy (i) (hi : 0 < i) : z i = y i := if_neg hi.ne'
    have band_eq : band c z = band c y := by
      unfold band; exact sum_congr rfl fun i _ => by rw [zy _ (by omega)]
    have big : (band c y).card + y 1 ≤ n*m := by
      have le : n ≤ n*m := by simpa using Nat.mul_le_mul_left n (show 1 ≤ m by omega)
      dsimp [n] at *; omega
    have down (i) (hi : i < c) : z (i+1) ≤ z i := by
      rw [zy _ (by omega)]
      by_cases eq : i = 0
      · subst i; simp [z]; omega
      rw [zy i (by omega)]
      exact hy i (i+1) (by omega) (by omega) hi
    have mass : ∑ i ∈ range (c+1), z i = n*m := by
      rw [← mass_total,band_eq]
      have e : z 0 = n*m-(band c y).card := by simp [z]
      omega
    have wt : ∑ i ∈ range (c+1), i*z i = c*m := by rw [← weight_total,band_eq,hm]
    obtain ⟨B,hB,hcov⟩ := h n c m c (by dsimp [n]; omega) hc (by omega) le_rfl
      (by dsimp [n]; omega) z down mass wt
    have pack : Pack c (∑ i, strip (B i)) := by
      exact Pack.batch _ _ fun i _ => Pack.single ((strip_sum _).trans (hB i).2.2)
    have rem : strip (Multiset.replicate (z 0) 0) = 0 := by
      change Multiset.filter (fun v : ℕ => 0 < v) (Multiset.replicate (z 0) 0) = 0
      simp [Multiset.mem_replicate]
    rw [← map_sum,hcov,split,band_eq,map_add,rem,add_zero,strip_keep _ (fun _ h => (band_mem h).1)] at pack
    exact pack
  · intro h n K m c _ hK _ hk hn y hy mass wt
    exact complete (h c (by omega)) hK hk y (fun v _ hv => hy v hv) mass wt (.inl hn)

end PositiveBlocks

/-!
Layer scan for positive groups. Liuning Peng with OpenAI Codex, after
@Alex-Bouchet, Left to Solve parent note 3261366. The only external
mathematical premise is stated explicitly. It is a restricted version of
Chen, Fu, Wang and Zhou, Theorem 1.1, Taiwanese J. Math. 9 (2005).
https://doi.org/10.11650/twjm/1500407887
-/

open Finset
namespace PositiveBlocks

private def row (l : ℕ) : Bag := ∑ i ∈ range l, ({i+1} : Bag)

private def tri (l : ℕ) := (row l).sum

theorem tri_step (l : ℕ) : tri (l+1) = tri l + (l+1) := by
  simp [tri,row,sum_range_succ]

theorem tri_twice (l : ℕ) : 2*tri l = l*(l+1) := by
  induction l with
  | zero => simp [tri,row]
  | succ l ih => rw [tri_step]; nlinarith

theorem tri_le {l j : ℕ} (h : l ≤ j) : tri l ≤ tri j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [tri_step]; omega

theorem tri_low (l : ℕ) : 2*l ≤ tri l + 1 := by
  have e := tri_twice l
  rcases l with _|l
  · omega
  · rcases l with _|l
    · omega
    · nlinarith

theorem tri_big {l c : ℕ} (hw : 2*l < c) (large : c+2 ≤ tri l) :
    5 ≤ l ∧ 3*l ≤ tri l := by
  have e := tri_twice l
  have h : 5 ≤ l := by
    by_contra! bad
    have := Nat.mul_le_mul_right l bad
    nlinarith
  exact ⟨h,by nlinarith⟩

private def little (l x : ℕ) : ℕ := if 0 < x ∧ x < l then 1 else 0

/-- Single layer realization. Zero demands denote empty pieces and are ignored
in the count of positive small demands. The other q pieces have sum c. -/
private def OneLayer : Prop :=
  ∀ l c a b d e q : ℕ, 1 ≤ l → 2*l < c →
    tri l = a+b+d+e+c*q →
    little l a + little l b + little l d + little l e ≤ 1 →
    ∃ A B D E X : Bag, A.sum = a ∧ B.sum = b ∧ D.sum = d ∧ E.sum = e ∧
      (a=0 → A=0) ∧ (b=0 → B=0) ∧ (d=0 → D=0) ∧ (e=0 → E=0) ∧
      Pack c X ∧ row l = A+B+D+E+X

private def Ready (l a b : ℕ) : Prop :=
  little l a + little l b ≤ 1 ∧
    (b ≠ 0 → a+b ≤ tri l ∧
      (0 < little l a + little l b → a+b+l ≤ tri l))

private def need (c v : ℕ) := if v = 0 then 0 else c-v

lemma one_ready (l a : ℕ) : Ready l a 0 := by
  simp only [Ready,little]; split_ifs <;> omega

/-- If a short end conflicts with a short beginning, one full bin can be
split with the end. This produces two requests for the next layer. -/
lemma repair {l j c r : ℕ} (lj : l ≤ j) (h : 2*j < c)
    (big : c+2 ≤ tri l) (pr : 0 < r) (rl : r < l) :
    ∃ d e : ℕ, d+e = c+r ∧ l ≤ d ∧ l ≤ e ∧ d < c ∧ e < c ∧
      Ready j (need c d) (need c e) := by
  have ge := tri_le lj
  have high := (tri_big h (by omega)).2
  by_cases fit : 2*j ≤ c-r
  · refine ⟨c-j,j+r,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Ready,need,need,if_neg (by omega),if_neg (by omega)]
    have z1 : little j (c-(c-j)) = 0 := if_neg (by omega)
    have z2 : little j (c-(j+r)) = 0 := if_neg (by omega)
    rw [z1,z2]
    omega
  · refine ⟨l,c+r-l,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Ready,need,need,if_neg (by omega),if_neg (by omega)]
    have z1 : little j (c-l) = 0 := if_neg (by omega)
    have z2 : little j (c-(c+r-l)) = 1 := if_pos (by omega)
    rw [z1,z2]
    omega

lemma conflict {l a b c q r : ℕ} (go : Ready l a b)
    (eq : tri l = a+b+r+c*q) (bad : 1 < little l a + little l b + little l r) :
    0 < q ∧ 0 < r ∧ r < l ∧ c+2 ≤ tri l := by
  have h := tri_low l
  obtain ⟨ready,room⟩ := go
  have ca : little l a + little l b = 1 := by unfold little at *; split_ifs at * <;> omega
  have cr : 0 < r ∧ r < l := by unfold little at *; split_ifs at * <;> omega
  have ab : 0 < a+b := by unfold little at ca; split_ifs at ca <;> omega
  have pq : 0 < q := by
    by_contra! bh
    rw [show q=0 by omega,mul_zero] at eq
    by_cases bz : b=0
    · subst b
      unfold little at ca
      split_ifs at ca <;> omega
    · have := (room bz).2 (by omega)
      omega
  have le : c ≤ c*q := by simpa using Nat.mul_le_mul_left c pq
  exact ⟨pq,cr.1,cr.2,by omega⟩

private def Pending (c a : ℕ) (X : Bag) : Prop :=
  (a=0 ∧ X=0) ∨ (0 < a ∧ 0 < X.sum ∧ X.sum + a = c)

lemma Pending.close {c a : ℕ} {X A : Bag} (hp : Pending c a X)
    (ha : A.sum = a) (hz : a=0 → A=0) : Pack c (X+A) := by
  rcases hp with ⟨h,e⟩|⟨_,_,e⟩
  · rw [e,hz h,add_zero]; exact .empty
  · exact Pack.single (by rw [Multiset.sum_add,ha,e])

lemma Pending.start {c a : ℕ} {A : Bag} (ac : a < c)
    (ha : A.sum = a) (hz : a=0 → A=0) : Pending c (need c a) A := by
  unfold need
  split
  next h => exact Or.inl ⟨rfl,hz h⟩
  next => exact Or.inr ⟨by omega,by omega,by omega⟩

private def rows : List ℕ → Bag
  | [] => 0
  | l :: ls => row l + rows ls

lemma divisible {c : ℕ} {A B T : Bag} (h : c ∣ A.sum) (eq : A = B+T) (hb : Pack c B) :
    c ∣ T.sum := by
  rw [eq,Multiset.sum_add] at h
  exact (Nat.dvd_add_iff_right hb.divides).mpr h
end PositiveBlocks

/-!
The layer allocation scan of @Alex-Bouchet (Left to Solve, 3261366).
Lean implementation by Liuning Peng with OpenAI Codex.
-/
open Finset
namespace PositiveBlocks

lemma pending_last {c a : ℕ} {X : Bag} (_pos : 0 < c) (hp : Pending c a X)
    (dv : c ∣ X.sum) : a = 0 ∧ X = 0 := by
  rcases hp with t|⟨ha,posX,he⟩
  · exact t
  · have := Nat.le_of_dvd posX dv
    omega

private def Front (ls : List ℕ) (a b : ℕ) : Prop :=
  (ls = [] → b = 0) ∧ (∀ j tail, ls = j::tail → Ready j a b)

lemma Front.one (ls : List ℕ) (a : ℕ) : Front ls a 0 :=
  ⟨fun _ => rfl,fun _ _ _ => one_ready _ _⟩

lemma next_cut (c l a b : ℕ) (ls : List ℕ) (hc : 2*l < c)
    (ready : Ready l a b) (fit : a+b ≤ tri l)
    (ord : ∀ j ∈ ls, l ≤ j) (width : ∀ j ∈ ls, 2*j < c)
    (last : ls=[] → c ∣ (tri l - (a+b))) :
    ∃ d e q : ℕ, d < c ∧ e < c ∧
      tri l = a+b+d+e+c*q ∧
      little l a + little l b + little l d + little l e ≤ 1 ∧
      Front ls (need c d) (need c e) := by
  let w := tri l - (a+b)
  let r := w%c
  let q := w/c
  have rc : r < c := Nat.mod_lt _ (by omega)
  have eq : tri l = a+b+r+c*q := by
    have h : r+c*q = w := Nat.mod_add_div _ _
    have : w+(a+b) = tri l := Nat.sub_add_cancel fit
    omega
  by_cases ok : little l a + little l b + little l r ≤ 1
  · refine ⟨r,0,q,rc,by omega,by omega,?_,?_⟩
    · simpa [show little l 0 = 0 from if_neg (by omega)]
    · rw [show need c 0 = 0 by simp [need]]
      exact Front.one _ _
  · obtain ⟨pq,pr,rl,big⟩ := conflict ready eq (by omega)
    cases ls with
    | nil =>
      have zero : r = 0 := Nat.mod_eq_zero_of_dvd (last rfl)
      omega
    | cons j tail =>
      have lj := ord j (by simp)
      have h := width j (by simp)
      obtain ⟨d,e,de,dl,el,dc,ec,follow⟩ := repair lj h big pr rl
      refine ⟨d,e,q-1,dc,ec,?_,?_,?_⟩
      · have m : c*q = c*(q-1)+c := by rw [← Nat.mul_succ, show (q-1).succ = q by omega]
        omega
      · rw [show little l d = 0 from if_neg (by omega),show little l e = 0 from if_neg (by omega)]
        have := ready.1
        omega
      · exact ⟨by simp,fun k xs he => by cases he; exact follow⟩

set_option maxHeartbeats 1600000 in
theorem scan (single : OneLayer) {c : ℕ} (pos : 0 < c)
    (ls : List ℕ) (a b : ℕ) (X Y : Bag)
    (sort : ls.Pairwise (· ≤ ·)) (width : ∀ j ∈ ls, 1 ≤ j ∧ 2*j < c)
    (left : Pending c a X) (right : Pending c b Y) (front : Front ls a b)
    (dv : c ∣ (X+Y+rows ls).sum) : Pack c (X+Y+rows ls) := by
  induction ls generalizing a b X Y with
  | nil =>
    have by0 := front.1 rfl
    have ey : Y = 0 := by rcases right with e|e; exact e.2; omega
    rw [ey,rows,add_zero,add_zero] at dv ⊢
    rw [(pending_last pos left dv).2]
    exact Pack.empty
  | cons l tail ih =>
    obtain ⟨ord,st⟩ := List.pairwise_cons.mp sort
    have ⟨pl,lc⟩ := width l (by simp)
    have rest (j) (hj : j ∈ tail) := width j (List.mem_cons_of_mem _ hj)
    have rd := front.2 l tail rfl
    rw [rows] at dv ⊢
    by_cases fit : a+b ≤ tri l
    · have last : tail = [] → c ∣ (tri l - (a+b)) := by
        intro e
        have zero : c ∣ X.sum+a := by
          rcases left with ⟨u,v⟩|⟨_,_,w⟩
          · simp [u,v]
          · rw [w]
        have zero' : c ∣ Y.sum+b := by
          rcases right with ⟨u,v⟩|⟨_,_,w⟩
          · simp [u,v]
          · rw [w]
        rw [e,rows,add_zero,Multiset.sum_add,Multiset.sum_add] at dv
        apply (Nat.dvd_add_iff_right (dvd_add zero zero')).mpr
        rw [show X.sum+a+(Y.sum+b)+(tri l-(a+b)) = X.sum+Y.sum+(row l).sum by unfold tri at *; omega]
        exact dv
      obtain ⟨d,e,q,dc,ec,eq,lim,next⟩ := next_cut c l a b tail lc rd fit ord
        (fun j hj => (rest j hj).2) last
      obtain ⟨A,B,D,E,Z,ea,eb,ed,ee,za,zb,zd,ze,pack,re⟩ :=
        single l c a b d e q pl lc eq lim
      have done := ((left.close ea za).add (right.close eb zb)).add pack
      have perm : X+Y+(row l+rows tail) = (X+A+(Y+B)+Z)+(D+E+rows tail) := by
        rw [re]; ac_rfl
      rw [perm]
      exact done.add (ih _ _ D E st rest (Pending.start dc ed zd) (Pending.start ec ee ze)
        next (divisible dv perm done))
    · have bz : b = 0 := by
        by_contra bad
        exact fit (rd.2 bad).1
      have ey : Y = 0 := by rcases right with e|e; exact e.2; omega
      have next : Pending c (a-tri l) (X+row l) := by
        right
        have lt : tri l < a := by omega
        rcases left with ⟨e,_⟩|⟨_,px,e⟩
        · omega
        rw [Multiset.sum_add]
        change _ ∧ 0 < X.sum + tri l ∧ X.sum + tri l + _ = _
        omega
      have eq : X+Y+(row l+rows tail) = (X+row l)+0+rows tail := by rw [ey,add_zero,add_zero,add_assoc]
      rw [eq] at dv ⊢
      exact ih _ 0 _ 0 st rest next (Or.inl ⟨rfl,rfl⟩) (Front.one _ _) dv
end PositiveBlocks

/-!
A conditional proof of the c ≤ n branch of Denewade 2.27 via a
prescribed-sums theorem for a set, with the premise made explicit.
Liuning Peng with OpenAI Codex. See Layers for the original sources.
-/
open Finset
namespace PositiveBlocks

theorem rows_append (S T : List ℕ) : rows (S++T) = rows S + rows T := by
  induction S with
  | nil => simp [rows]
  | cons l S ih => simp [rows,ih,add_assoc]

theorem rows_copies (l j : ℕ) : rows (List.replicate j l) = j • row l := by
  induction j with
  | zero => simp [rows]
  | succ j ih => rw [List.replicate_succ,rows,ih,succ_nsmul,add_comm]

lemma next_band (k : ℕ) (y : ℕ → ℕ) (hy : Down (k+1) y) :
    band (k+1) y = band k (fun v => y v - y (k+1)) + y (k+1) • row (k+1) := by
  have dist (a b : ℕ) : a • (∑ i ∈ range b, ({i+1} : Bag)) =
      ∑ i ∈ range b, a • ({i+1} : Bag) := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ,sum_range_succ (fun i => a • ({i+1} : Bag)),nsmul_add,ih]
  unfold band row
  rw [sum_range_succ,sum_range_succ (fun i => ({i+1} : Bag)),nsmul_add,dist,
    ← add_assoc,Multiset.nsmul_singleton]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have le := hy (i+1) (k+1) (by omega) (by have := mem_range.mp hi; omega) le_rfl
  rw [Multiset.nsmul_singleton,← Multiset.replicate_add,Nat.sub_add_cancel le]

theorem layers (k : ℕ) (y : ℕ → ℕ) (hy : Down k y) :
    ∃ ls : List ℕ, rows ls = band k y ∧ ls.Pairwise (· ≤ ·) ∧
      ∀ j ∈ ls, 1 ≤ j ∧ j ≤ k := by
  induction k generalizing y with
  | zero => exact ⟨[],by simp [band,rows],by simp,by simp⟩
  | succ k ih =>
    have down : Down k (fun v => y v - y (k+1)) :=
      fun i j pi ij jk => Nat.sub_le_sub_right (hy i j pi ij (by omega)) _
    obtain ⟨ls,e,ord,h⟩ := ih _ down
    let tail := List.replicate (y (k+1)) (k+1)
    have top (v) (hv : v ∈ tail) : v = k+1 := (List.mem_replicate.mp hv).2
    refine ⟨ls++tail,?_,?_,?_⟩
    · rw [rows_append,e,rows_copies,next_band k y hy]
    · rw [List.pairwise_append]
      refine ⟨ord,?_,?_⟩
      · have rep (a : ℕ) : (List.replicate a (k+1)).Pairwise (· ≤ ·) := by
          induction a with
          | zero => simp
          | succ a ih =>
            rw [List.replicate_succ,List.pairwise_cons]
            exact ⟨fun i hi => by have := (List.mem_replicate.mp hi).2; omega,ih⟩
        exact rep _
      · intro i hi j hj
        rw [top j hj]; exact le_trans (h i hi).2 (by omega)
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact ⟨(h i hi).1,(h i hi).2.trans (by omega)⟩
      · rw [top i hi]; omega

theorem odd_layers (h : OneLayer) (d : ℕ) : Core (2*d+1) := by
  intro k hk y hy dv
  obtain ⟨ls,e,sort,le⟩ := layers k y hy
  rw [← e] at dv ⊢
  have b : ∀ j ∈ ls, 1 ≤ j ∧ 2*j < 2*d+1 := by
    intro j hj
    have := le j hj
    omega
  have s := scan h (by omega : 0 < 2*d+1) ls 0 0 0 0 sort b
    (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) (Front.one _ _) (by simpa using dv)
  simpa using s

theorem long_rows_of_one_layer (h : OneLayer) : LongRows :=
  long_iff_odd.mpr (odd_layers h)

end PositiveBlocks

/-!
The sole prescribed-sums premise, identified with Chen, Fu, Wang and Zhou,
Theorem 1.1 (2005), in a version with empty bins allowed.
Liuning Peng with OpenAI Codex.
-/
open Finset
namespace PositiveBlocks

private def Prescribed : Prop :=
  ∀ l m : ℕ, 1 ≤ l → ∀ t : Fin m → ℕ,
    (∑ i, t i) = tri l → (∑ i, little l (t i)) ≤ 1 →
    ∃ f : Fin m → Bag, (∑ i, f i) = row l ∧ ∀ i, (f i).sum = t i

lemma prescribed_layer (h : Prescribed) : OneLayer := by
  intro l c a b d e q pl hc ht hi
  let t : Fin (q+4) → ℕ :=
    Fin.cons a (Fin.cons b (Fin.cons d (Fin.cons e (fun _ : Fin q => c))))
  have expand {M : Type} [AddCommMonoid M] (F : ℕ → M) :
      (∑ i, F (t i)) = F a + (F b + (F d + (F e + q • F c))) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [t,Fin.cons_zero,Fin.cons_succ,sum_const,card_univ,Fintype.card_fin]
  have mass : ∑ i, t i = tri l := by
    have s := expand id
    simp only [id_eq,smul_eq_mul,mul_comm q c] at s
    omega
  have lim : ∑ i, little l (t i) ≤ 1 := by
    rw [expand (little l), show little l c = 0 from if_neg (by omega),smul_eq_mul,mul_zero]
    omega
  obtain ⟨f,hf,weight⟩ := h l (q+4) pl t mass lim
  have zero (i) (hz : t i = 0) : f i = 0 := by
    have sm := weight i
    have le := (row_length (f i) (fun v hv => by
      have vv : v ∈ row l := by rw [← hf]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp vv
      have := Multiset.mem_singleton.mp hj
      omega)).1
    exact Multiset.card_eq_zero.mp (by omega)
  let u := fun i : Fin q => f i.succ.succ.succ.succ
  let ia := (0 : Fin (q+4))
  let ib := (0 : Fin (q+3)).succ
  let id' := (0 : Fin (q+2)).succ.succ
  let ie := (0 : Fin (q+1)).succ.succ.succ
  have ta : t ia = a := by simp only [Fin.cons_zero,t,ia]
  have tb : t ib = b := by simp only [Fin.cons_zero,Fin.cons_succ,t,ib]
  have td : t id' = d := by simp only [Fin.cons_zero,Fin.cons_succ,t,id']
  have te : t ie = e := by simp only [Fin.cons_zero,Fin.cons_succ,t,ie]
  refine ⟨f ia,f ib,f id',f ie,∑ i, u i,(weight ia).trans ta,(weight ib).trans tb,
    (weight id').trans td,(weight ie).trans te,fun z => zero _ (ta.trans z),
    fun z => zero _ (tb.trans z),fun z => zero _ (td.trans z),fun z => zero _ (te.trans z),?_,?_⟩
  · apply Pack.batch
    intro i _
    apply Pack.single
    unfold u
    rw [weight]; simp [t]
  · rw [← hf,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [ia,ib,id',ie,u,add_assoc]

theorem long_rows_of_prescribed (h : Prescribed) : LongRows :=
  long_rows_of_one_layer (prescribed_layer h)
end PositiveBlocks

/-!
Eliminating virtual labels from an exact partition.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou.
-/
namespace PrescribedSums
open Finset
private abbrev Bins := Multiset Bag

private def Proper (B : Bag) := 2 ≤ B.card ∧ ∀ i ∈ B, 1 ≤ i
private def Realizes (A X : Bag) : Prop :=
  ∃ P : Bins, P.map Multiset.sum = A ∧ P.sum = X ∧ ∀ B ∈ P, Proper B

lemma whole_mem {v : ℕ} {P : Bins} (h : v ∈ P.sum) : ∃ B ∈ P, v ∈ B := by
  induction P using Multiset.induction_on with
  | empty => simp at h
  | cons B P ih =>
    rw [Multiset.sum_cons,Multiset.mem_add] at h
    rcases h with h|h
    · exact ⟨B,by simp,h⟩
    · obtain ⟨C,hc,e⟩ := ih h
      exact ⟨C,by simp [hc],e⟩

lemma Proper.avoid {B : Bag} (h : Proper B) : B.sum ∉ B := by
  have weight (T : Bag) (hp : ∀ i ∈ T, 1 ≤ i) : T.card ≤ T.sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons v T ih =>
      have := hp v (by simp)
      have := ih (fun i hi => hp i (by simp [hi]))
      rw [Multiset.sum_cons,Multiset.card_cons]
      omega
  intro bad
  obtain ⟨T,eq⟩ := Multiset.exists_cons_of_mem bad
  have e := congrArg Multiset.sum eq
  rw [Multiset.sum_cons] at e
  have size := h.1
  rw [eq,Multiset.card_cons] at size
  have := weight T (fun i hi => h.2 i (by rw [eq]; simp [hi]))
  omega

theorem cancel_one {v : ℕ} {A X : Bag}
    (sol : Realizes ({v}+A) ({v}+X)) : Realizes A X := by
  obtain ⟨P,assign,total,good⟩ := sol
  have m : v ∈ P.map Multiset.sum := by rw [assign]; simp
  obtain ⟨B,bm,w⟩ := Multiset.mem_map.mp m
  have pb := good B bm
  obtain ⟨Q,e⟩ := Multiset.exists_cons_of_mem bm
  have vq : v ∈ Q.sum := by
    have h : v ∈ P.sum := by rw [total]; simp
    rw [e,Multiset.sum_cons,Multiset.mem_add] at h
    exact h.resolve_left (fun bad => pb.avoid (by rwa [w]))
  obtain ⟨C,cm,vc⟩ := whole_mem vq
  have pc := good C (by rw [e]; simp [cm])
  obtain ⟨R,d⟩ := Multiset.exists_cons_of_mem cm
  obtain ⟨U,f⟩ := Multiset.exists_cons_of_mem vc
  refine ⟨(B+U) ::ₘ R,?_,?_,?_⟩
  · rw [e,d,Multiset.map_cons,Multiset.map_cons,w,Multiset.singleton_add] at assign
    have eq : C.sum ::ₘ (R.map Multiset.sum) = A := by
      apply add_left_cancel (a:=({v} : Bag))
      simpa only [Multiset.singleton_add] using assign
    rw [Multiset.map_cons,Multiset.sum_add,w]
    rw [f,Multiset.sum_cons] at eq
    exact eq
  · rw [e,d,Multiset.sum_cons,Multiset.sum_cons,f,← Multiset.singleton_add] at total
    rw [Multiset.sum_cons]
    apply add_left_cancel (a:=({v} : Bag))
    exact Eq.trans (by ac_rfl) total
  · intro W hw
    rcases Multiset.mem_cons.mp hw with rfl|wr
    · refine ⟨by rw [Multiset.card_add]; have := pb.1; omega,?_⟩
      intro i hi
      rcases Multiset.mem_add.mp hi with hi|hi
      · exact pb.2 i hi
      · exact pc.2 i (by rw [f]; simp [hi])
    · exact good W (by rw [e,d]; simp [wr])

theorem cancel_common {A X : Bag} (V : Bag)
    (sol : Realizes (A+V) (X+V)) : Realizes A X := by
  induction V using Multiset.induction_on with
  | empty => simpa using sol
  | cons v V ih =>
    rw [← Multiset.singleton_add,← add_assoc,← add_assoc,
        add_comm A ({v} : Bag),add_comm X ({v} : Bag),add_assoc,add_assoc] at sol
    exact ih (cancel_one sol)

lemma realize_pairs {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    Realizes (∑ i, ({a i + b i} : Bag)) ((∑ i, ({a i} : Bag)) + ∑ i, ({b i} : Bag)) := by
  let f (i : ι) : Bag := {a i}+{b i}
  refine ⟨∑ i, ({f i} : Bins),?_,?_,?_⟩
  · change Multiset.mapAddMonoidHom Multiset.sum (∑ i, ({f i} : Bins)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change (({f i} : Bins).map Multiset.sum) = _
    simp [f]
  · rw [Multiset.sum_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => Multiset.sum_singleton _
  · intro B hb
    obtain ⟨i,_,he⟩ := Multiset.mem_sum.mp hb
    rw [Multiset.mem_singleton.mp he]
    simp [Proper,f]
    exact ⟨pa i,pb i⟩

end PrescribedSums

/-!
Disjoint realization of demands of size at least the largest label.
Liuning Peng with OpenAI Codex, after Chen, Fu, Wang and Zhou.
-/
open Finset
namespace PrescribedSums
open PositiveBlocks (row tri tri_twice tri_step)

private def Fits (n : ℕ) (A : Bag) : Prop :=
  ∃ P : Bins, P.map Multiset.sum = A ∧ P.sum ≤ row n

lemma Problem.fit (p : Problem) : Fits (p.D+p.k) p.A := by
  obtain ⟨V,g,fix⟩ := p.closed
  let low := ∑ i, ({p.D - p.x V i} : Bag)
  let real := labels p.D (range p.k)
  have top : (∑ i, ({p.D+1+p.y V i} : Bag)) = real + labels p.D V := by
    rw [p.cover_high V g (fun i => ({p.D+1+i} : Bag)),p.complete_high V g fix,fix]
    rfl
  have sol := realize_pairs (fun i => p.D-p.x V i) (fun i => p.D+1+p.y V i)
    (fun i => Nat.sub_pos_of_lt (p.boundX V g i).1) (fun _ => by omega)
  rw [p.wants V g, top,← add_assoc] at sol
  obtain ⟨P,assigned,cov,_⟩ := cancel_common (labels p.D V) (X:=low+real) sol
  have le : low ≤ row p.D := by
    have sub : p.lowPos V ⊆ range p.D := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (p.boundX V g j).1
    change (∑ i, ({p.D-p.x V i} : Bag)) ≤ _
    rw [← sum_image (f:=fun i => ({p.D-i} : Bag)) (g:=p.x V) (p.injX V).injOn]
    calc
      _ ≤ ∑ i ∈ range p.D, ({p.D-i} : Bag) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Multiset.zero_le _)
      _ = row p.D := by
        rw [row,← sum_range_reflect (fun i => ({i+1} : Bag)) p.D]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show p.D-1-i+1=p.D-i by omega]
  have eq : row (p.D+p.k) = row p.D + real := by
    rw [row,sum_range_add]
    unfold real row labels
    congr 1
    exact sum_congr rfl fun i _ => by rw [show p.D+i+1=p.D+1+i by omega]
  exact ⟨P,assigned,by rw [cov,eq]; exact add_le_add le le_rfl⟩

theorem large_fits (n : ℕ) (A : Bag) (hi : ∀ v ∈ A, n < v)
    (room : A.sum < tri n) : Fits n A := by
  have lower : A.card * (n+1) ≤ A.sum := by
    clear room
    induction A using Multiset.induction_on with
    | empty => simp
    | cons v A ih =>
      have h := ih (fun w hw => hi w (by simp [hw]))
      have := hi v (by simp)
      rw [Multiset.card_cons,Multiset.sum_cons,Nat.succ_mul]
      omega
  have e := tri_twice n
  have space : 2*A.card < n := by
    exact Nat.lt_of_mul_lt_mul_right (show (2*A.card)*(n+1) < n*(n+1) by nlinarith)
  let p : Problem := {
    D := n-A.card
    k := A.card
    A := A
    count := rfl
    large := by rw [Nat.sub_add_cancel (by omega : A.card ≤ n)]; exact hi
    space := by omega
    room := by rw [Nat.sub_add_cancel (by omega : A.card ≤ n)]; omega
  }
  have h := p.fit
  change Fits (n-A.card+A.card) A at h
  rwa [Nat.sub_add_cancel (by omega : A.card ≤ n)] at h

theorem Fits.insert {n : ℕ} {A : Bag} (fit : Fits n A) :
    Fits (n+1) ((n+1) ::ₘ A) := by
  obtain ⟨P,h,le⟩ := fit
  refine ⟨({n+1} : Bag) ::ₘ P,by simp [h],?_⟩
  rw [Multiset.sum_cons,row,sum_range_succ,add_comm]
  exact add_le_add le le_rfl

theorem fits (n : ℕ) (A : Bag) (hi : ∀ v ∈ A, v = 0 ∨ n ≤ v)
    (room : A.sum < tri n) : Fits n A := by
  induction A using Multiset.strongInductionOn generalizing n with
  | _ A ih =>
    by_cases zero : 0 ∈ A
    · obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem zero
      have f := ih R (by rw [e]; exact Multiset.lt_cons_self _ _) n (fun v hv => hi v (by rw [e];simp [hv]))
        (by rw [e,Multiset.sum_cons] at room; omega)
      obtain ⟨P,h,le⟩ := f
      exact ⟨(0 : Bag) ::ₘ P,by simp [h,e],by simpa using le⟩
    by_cases used : n ∈ A
    · cases n with
      | zero => contradiction
      | succ n =>
        obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem used
        rw [e]
        apply Fits.insert
        apply ih R (by rw [e];exact Multiset.lt_cons_self _ _)
        · intro v hv
          have := hi v (by rw [e];simp [hv])
          omega
        · rw [e,Multiset.sum_cons,tri_step] at room
          omega
    apply large_fits n A _ room
    intro v hv
    have nz : v ≠ 0 := by rintro rfl; contradiction
    have ne : v ≠ n := by rintro rfl; contradiction
    have := hi v hv
    omega

end PrescribedSums

/-!
A Lean proof of the prescribed-sums theorem and its consequence for Denewade 2.27.
Liuning Peng with OpenAI Codex. The single-set theorem is due to Chen,
Fu, Wang and Zhou, Taiwanese J. Math. (2005), Theorem 1.1. The scan
across layers follows @Alex-Bouchet, Left to Solve note 3261366.
-/
open Finset
namespace PrescribedSums
open PositiveBlocks (row tri tri_twice little Prescribed)

lemma sum_bins (P : Bins) : (P.map Multiset.sum).sum = P.sum.sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons X P ih => simp [ih]

lemma sum_map_list {m : ℕ} (t : Fin m → ℕ) (F : ℕ → ℕ) :
    ((listBag t).map F).sum = ∑ i, F (t i) := by
  rw [← list_map,listBag,Multiset.sum_sum]
  simp

lemma enumerate {m : ℕ} (t : Fin m → ℕ) (P : Bins) (map : P.map Multiset.sum = listBag t) :
    ∃ f : Fin m → Bag, (∑ i, f i) = P.sum ∧ ∀ i, (f i).sum = t i := by
  induction m generalizing P with
  | zero =>
    have eq : P.card = 0 := by simpa [list_size] using congrArg Multiset.card map
    rw [Multiset.card_eq_zero.mp eq]
    exact ⟨fun _ => 0,by simp,fun i => Fin.elim0 i⟩
  | succ m ih =>
    have ex : t 0 ∈ P.map Multiset.sum := by rw [map]; exact list_mem.mpr ⟨0,rfl⟩
    obtain ⟨X,hx,e⟩ := Multiset.mem_map.mp ex
    obtain ⟨Q,eq⟩ := Multiset.exists_cons_of_mem hx
    rw [eq,Multiset.map_cons,e,← Multiset.singleton_add,listBag,Fin.sum_univ_succ] at map
    obtain ⟨f,hf,wf⟩ := ih (fun i => t i.succ) Q (add_left_cancel map)
    refine ⟨Fin.cons X f,?_,?_⟩
    · rw [eq,Multiset.sum_cons,Fin.sum_univ_succ]; simp [hf]
    · intro i
      exact Fin.cases (by simpa using e) (fun j => by simpa using wf j) i

lemma member_le {v : ℕ} {s : Bag} (h : v ∈ s) : v ≤ s.sum := by
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem h
  rw [e,Multiset.sum_cons]; omega

lemma reserve {l : ℕ} {A : Bag} (pos : 0 < A.sum)
    (lim : (A.map (little l)).sum ≤ 1) :
    ∃ w R, 0 < w ∧ A = w ::ₘ R ∧ ∀ i ∈ R, i=0 ∨ l ≤ i := by
  by_cases small : ∃ w ∈ A, 0 < w ∧ w < l
  · obtain ⟨w,hw,p,e⟩ := small
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hw
    rw [eq,Multiset.map_cons,Multiset.sum_cons,show little l w = 1 from if_pos ⟨p,e⟩] at lim
    refine ⟨w,R,p,eq,?_⟩
    intro v hv
    have h := member_le (Multiset.mem_map.mpr ⟨v,hv,rfl⟩ :
        little l v ∈ R.map (little l))
    by_cases low : 0 < v ∧ v < l
    · rw [show little l v = 1 from if_pos low] at h
      omega
    · omega
  · have choose (s : Bag) (h : 0 < s.sum) : ∃ i ∈ s, 0 < i := by
      induction s using Multiset.induction_on with
      | empty => simp at h
      | cons i s ih =>
        by_cases z : i=0
        · rw [z,Multiset.sum_cons,zero_add] at h
          obtain ⟨v,hv,vp⟩ := ih h
          exact ⟨v,by simp [hv],vp⟩
        · exact ⟨i,by simp,by omega⟩
    obtain ⟨w,hw,p⟩ := choose A pos
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hw
    refine ⟨w,R,p,eq,?_⟩
    intro v hv
    by_contra! bad
    exact small ⟨v,by rw [eq];simp [hv],by omega,bad.2⟩

theorem chen_fu_wang_zhou : Prescribed := by
  intro l m pl t total lim
  have wt : (listBag t).sum = tri l := by
    simp only [listBag,Multiset.sum_sum,Multiset.sum_singleton,total]
  have pos : 0 < (listBag t).sum := by
    rw [wt]
    have := tri_twice l
    nlinarith
  obtain ⟨w,A,pw,e,large⟩ := reserve (l:=l) pos (by rw [sum_map_list]; exact lim)
  rw [e,Multiset.sum_cons] at wt
  obtain ⟨P,hp,le⟩ := fits l A large (by omega)
  obtain ⟨X,hx⟩ := exists_add_of_le le
  have wx : X.sum = w := by
    have eq : tri l = P.sum.sum + X.sum := by rw [tri,hx,Multiset.sum_add]
    rw [← sum_bins,hp] at eq
    omega
  obtain ⟨f,hf,ew⟩ := enumerate t (X ::ₘ P) (by rw [Multiset.map_cons,hp,wx,e])
  rw [Multiset.sum_cons,add_comm,hx.symm] at hf
  exact ⟨f,hf,ew⟩

end PrescribedSums

namespace PositiveBlocks
open OMA.S_finance_monotone_count_vector_blocks

theorem all_long_rows : LongRows :=
  long_rows_of_prescribed PrescribedSums.chen_fu_wang_zhou

theorem positive_all (c : ℕ) (hc : 0 < c) : All c :=
  (core_equiv.mp (long_iff_odd.mp all_long_rows)) c hc

end PositiveBlocks


/-!
An exchange with controlled change in length.

Liuning Peng with OpenAI Codex. The bound for irreducible pairs is the
one-sided inequality of Sahs, Sissokho and Torf, A zero-sum theorem over Z,
Theorem 1, arXiv:1212.2690. We give a direct proof by recording the
remaining sum differences before consuming a term from the left bag.
-/
namespace BlockTrade
open Finset
private abbrev Bag := Multiset ℕ

/-- A cut through A into two nonempty parts, matched on the B side. -/
private def Cut (A B : Bag) : Prop :=
  ∃ X U Y V : Bag, A = X+U ∧ B = Y+V ∧ 0 < X.card ∧ 0 < U.card ∧ X.sum = Y.sum

variable {A B X Y : Bag} {K : ℕ}

private lemma peel {s : Bag} (h : s ≠ 0) : ∃ y T, s = y ::ₘ T := by
  induction s using Multiset.induction_on with
  | empty => exact (h rfl).elim
  | cons y T _ => exact ⟨y,T,rfl⟩

/-- Before a step consuming from the left, the nonnegative difference of
remaining sums belongs to S. Revisiting it would make a cut. -/
private lemma walk (A B : Bag) (K : ℕ) (nocut : ¬ Cut A B)
    (small : ∀ y ∈ B, y ≤ K) (S : Finset ℕ) (gap : X.sum < Y.sum + K)
    (xa : X ≤ A) (yb : Y ≤ B)
    (allowed : ∀ U V : Bag, U ≤ X → V ≤ Y → 0 < U.card → V.sum ≤ U.sum →
       U.sum - V.sum < K → U.sum - V.sum ∈ S) :
    X.card ≤ S.card := by
  induction h : X.card + Y.card using Nat.strong_induction_on generalizing X Y S with
  | h n ih =>
    by_cases empty : X.card = 0
    · omega
    by_cases gt : X.sum < Y.sum
    · obtain ⟨y,T,ey⟩ := peel (s:=Y) (by
        intro e;rw [e,Multiset.sum_zero] at gt;omega)
      have ty : T ≤ Y := by rw [ey];exact (Multiset.lt_cons_self _ _).le
      have yk := small y (by
        obtain ⟨U,eu⟩ := exists_add_of_le yb
        rw [eu,ey];simp)
      rw [ey,Multiset.sum_cons] at gt
      rw [ey,Multiset.card_cons] at h
      exact ih _ (by omega : X.card + T.card < n) S (by omega) xa (ty.trans yb)
        (fun U V ux vt => allowed U V ux (vt.trans ty)) rfl
    · obtain ⟨x,T,ex⟩ := peel (s:=X) (by
        intro e;rw [e,Multiset.card_zero] at empty;contradiction)
      let d := X.sum-Y.sum
      have dm : d ∈ S := allowed X Y le_rfl le_rfl (by omega) (by omega) (by omega)
      have tx : T ≤ X := by rw [ex]; exact (Multiset.lt_cons_self _ _).le
      have ts : T.sum ≤ X.sum := by rw [ex,Multiset.sum_cons]; omega
      have xc : X.card=T.card+1 := by rw [ex,Multiset.card_cons]
      have act (U V : Bag) (ut : U ≤ T) (vy : V ≤ Y) (un : 0 < U.card)
          (ge : V.sum ≤ U.sum) (lt : U.sum-V.sum < K) : U.sum-V.sum ∈ S.erase d := by
        refine mem_erase.mpr ⟨?_, allowed U V (ut.trans tx) vy un ge lt⟩
        intro eq
        obtain ⟨R,er⟩ := exists_add_of_le (ut.trans tx)
        obtain ⟨W,ew⟩ := exists_add_of_le vy
        obtain ⟨M,em⟩ := exists_add_of_le xa
        obtain ⟨N,en⟩ := exists_add_of_le yb
        have xr : X.sum=U.sum+R.sum := by rw [er,Multiset.sum_add]
        have yw : Y.sum=V.sum+W.sum := by rw [ew,Multiset.sum_add]
        have uc := Multiset.card_le_card ut
        have cr : X.card = U.card + R.card := by rw [er,Multiset.card_add]
        apply nocut
        refine ⟨R,U+M,W,V+N,by rw [em,er];ac_rfl,by rw [en,ew];ac_rfl,
          by omega,by rw [Multiset.card_add];omega,?_⟩
        unfold d at eq;omega
      have c := ih _ (by omega : T.card + Y.card < n) (S.erase d)
        (by omega) (tx.trans xa) yb act rfl
      rw [card_erase_of_mem dm] at c
      have : 0 < S.card := card_pos.mpr ⟨_,dm⟩
      omega

/-- In an equal-sum pair that admits no balanced proper cut through A,
the number of entries in A is at most the largest permissible entry in B. -/
theorem irreducible_bound (pk : 0 < K) (eq : A.sum=B.sum)
    (small : ∀ y ∈ B, y ≤ K) (nocut : ¬ Cut A B) : A.card ≤ K := by
  have h := walk (X:=A) (Y:=B) A B K nocut small (range K) (by omega) le_rfl le_rfl
    (fun _ _ _ _ _ _ lt => mem_range.mpr lt)
  rwa [card_range] at h

/-- A length imbalance can be reduced by between one and K−1 places.
The two selected subbags have exactly the same sum. -/
theorem trade (pk : 0 < K) (eq : A.sum=B.sum) (diff : B.card < A.card)
    (pos : ∀ x ∈ A, 0 < x) (small : ∀ y ∈ B, y ≤ K) :
    ∃ X U Y V : Bag, A = X+U ∧ B = Y+V ∧ X.sum = Y.sum ∧
      Y.card < X.card ∧ X.card ≤ K ∧ 0 < Y.card := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases cut : Cut A B
    · obtain ⟨X,U,Y,V,ea,eb,hx,hu,e⟩ := cut
      have leX : X ≤ A := by rw [ea]; exact le_add_of_nonneg_right (Multiset.zero_le _)
      have leU : U ≤ A := by rw [ea]; exact le_add_of_nonneg_left (Multiset.zero_le _)
      have xc : A.card=X.card+U.card := by rw [ea,Multiset.card_add]
      have yc : B.card=Y.card+V.card := by rw [eb,Multiset.card_add]
      have ltX : X < A := lt_of_le_of_ne leX (by intro r; have := congrArg Multiset.card r; omega)
      have ltU : U < A := lt_of_le_of_ne leU (by intro r; have := congrArg Multiset.card r; omega)
      by_cases xy : Y.card < X.card
      · obtain ⟨L,M,R,N,ex,ey,h⟩ := ih X ltX e xy
          (fun x h => pos x (by rw [ea];simp [h])) (fun y h => small y (by rw [eb];simp [h]))
        exact ⟨L,M+U,R,N+V,by rw [ea,ex,add_assoc],by rw [eb,ey,add_assoc],h⟩
      · have uv : U.sum = V.sum := by
          rw [ea,eb,Multiset.sum_add,Multiset.sum_add] at eq;omega
        obtain ⟨L,M,R,N,eu,ev,h⟩ := ih U ltU uv (by omega)
          (fun x h => pos x (by rw [ea];simp [h])) (fun y h => small y (by rw [eb];simp [h]))
        exact ⟨L,M+X,R,N+Y,by rw [ea,eu];ac_rfl,by rw [eb,ev];ac_rfl,h⟩
    · have le := irreducible_bound pk eq small cut
      refine ⟨A,0,B,0,by simp,by simp,eq,diff,le,?_⟩
      by_contra! zero
      rw [Multiset.card_eq_zero.mp (show B.card=0 by omega),Multiset.sum_zero] at eq
      obtain ⟨x,T,e⟩ := peel (s:=A) (by
        intro e;rw [e,Multiset.card_zero] at diff;omega)
      have := pos x (by rw [e];simp)
      rw [e,Multiset.sum_cons] at eq
      omega
end BlockTrade

/-!
For an arbitrary positive equal-sum partition on 1..K, all lengths can
simultaneously be brought within K−1 of each other. In particular a stock
of (K−2)(m−1) zeros suffices for padding when the total size is nm.
Liuning Peng with OpenAI Codex.
-/
namespace BlockTrade
open Finset
variable {m K c n z : ℕ} {stock : Bag}

private lemma change {M : Type} [AddCommMonoid M]
    (F G : Fin m → Bag) (φ : Bag → M) (i j : Fin m) (ne : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → G k=F k) :
    (∑ k, φ (G k)) + φ (F i) + φ (F j) = (∑ k, φ (F k)) + φ (G i) + φ (G j) := by
  have term (k : Fin m) :
      φ (G k) + (if k=i then φ (F i) else 0) + (if k=j then φ (F j) else 0) =
      φ (F k) + (if k=i then φ (G i) else 0) + (if k=j then φ (G j) else 0) := by
    by_cases ki : k=i
    · subst k;simp [ne, add_comm]
    by_cases kj : k=j
    · subst k;simp [ne.symm, add_comm]
    simp [ki,kj,same k ki kj]
  simpa [sum_add_distrib] using
    sum_congr (s₁:=univ) rfl fun k _ => term k

/-- This uses no monotonicity assumption. -/
theorem balance (pk : 0 < K) (range : ∀ x ∈ stock, 1 ≤ x ∧ x ≤ K)
    (F : Fin m → Bag) (wt : ∀ i, (F i).sum=c) (tot : ∑ i, F i=stock) :
    ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧ ∑ i, G i=stock ∧
      ∀ i j, (G i).card < (G j).card+K := by
  classical
  let energy (G : Fin m → Bag) := ∑ i, (G i).card^2
  let h := fun t => ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧
    ∑ i, G i=stock ∧ energy G=t
  have ex : ∃ t, h t := ⟨_,F,wt,tot,rfl⟩
  obtain ⟨G,vals,all,mg⟩ := Nat.find_spec ex
  refine ⟨G,vals,all,?_⟩
  intro i j
  by_contra! bad
  have ne : i ≠ j := by intro e;subst i;omega
  have inside (l) (v) (hv : v ∈ G l) : 1 ≤ v ∧ v ≤ K := by
    apply range
    rw [← all];exact Multiset.mem_sum.mpr ⟨l,mem_univ _,hv⟩
  obtain ⟨X,U,Y,V,gi,gj,eq,gain,lim,nz⟩ :=
    trade pk ((vals i).trans (vals j).symm) (by omega)
      (fun v hv => (inside i v hv).1) (fun v hv => (inside j v hv).2)
  let A := Y+U
  let B := X+V
  let H := fun k => if k=i then A else if k=j then B else G k
  have hi : H i=A := by simp [H]
  have hj : H j=B := by simp [H,ne.symm]
  have same (k) (ki : k ≠ i) (kj : k ≠ j) : H k=G k := by simp [H,ki,kj]
  have conserve : G i + G j = A+B := by unfold A B;rw [gi,gj];ac_rfl
  have hsum : ∑ k, H k=stock := by
    have t := change G H id i j ne same
    simp only [id_eq,hi,hj,all,add_assoc,conserve] at t
    exact add_right_cancel t
  have hwt (k) : (H k).sum=c := by
    by_cases ki : k=i
    · subst k;rw [hi,← vals i,gi,Multiset.sum_add,Multiset.sum_add,eq]
    by_cases kj : k=j
    · subst k;rw [hj,← vals j,gj,Multiset.sum_add,Multiset.sum_add,← eq]
    rw [same _ ki kj,vals]
  have low := Nat.find_min' ex (m:=energy H) ⟨H,hwt,hsum,rfl⟩
  rw [← mg] at low
  have t := change G H (fun R => R.card ^ 2) i j ne same
  rw [hi,hj] at t
  unfold energy at low
  have best : (G i).card^2+(G j).card^2 ≤ A.card^2+B.card^2 := by omega
  have gap : U.card > V.card := by
    rw [gi,gj,Multiset.card_add,Multiset.card_add] at bad;omega
  unfold A B at best
  rw [gi,gj,Multiset.card_add,Multiset.card_add,Multiset.card_add,Multiset.card_add] at best
  have p := Nat.mul_pos (show 0< X.card-Y.card by omega) (show 0< U.card-V.card by omega)
  have e1 : X.card-Y.card+Y.card=X.card := by omega
  have e2 : U.card-V.card+V.card=U.card := by omega
  nlinarith only [best,p,congrArg (fun d => d*(U.card-V.card)) e1,
    congrArg (fun d => X.card*d) e2,congrArg (fun d => Y.card*d) e2]

theorem lengths (pk : 0 < K) (range : ∀ x ∈ stock, 1 ≤ x ∧ x ≤ K)
    (F : Fin m → Bag) (wt : ∀ i, (F i).sum=c) (tot : ∑ i, F i=stock)
    (mass : stock.card+z=n*m) (room : (K-2)*(m-1) ≤ z) :
    ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧ ∑ i, G i=stock ∧ ∀ i, (G i).card≤ n := by
  obtain ⟨G,wg,eg,d⟩ := balance pk range F wt tot
  refine ⟨G,wg,eg,?_⟩
  intro i
  by_contra! long
  have le (j : Fin m) : n ≤ (G j).card + (K-2) := by have := d i j;omega
  have h := sum_le_sum (s:=univ.erase i) (fun j _ => le j)
  rw [sum_add_distrib,sum_const,sum_const,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,mul_comm (m-1) (K-2)] at h
  have total : (∑ j ∈ univ.erase i, (G j).card) + (G i).card = stock.card := by
    rw [sum_erase_add _ _ (mem_univ i),← Multiset.card_sum,eg]
  have mn : (m-1)*n + n = n*m := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ m by have := i.isLt;omega),mul_comm]
  omega
end BlockTrade

/-!
Exact integer blocks from a zero allowance. Only the multiplicities of
positive labels have to decrease. Liuning Peng with OpenAI Codex.
-/
namespace BlockTrade
open Finset OMA.S_finance_monotone_count_vector_blocks
open PositiveBlocks (band Down band_mem)
variable {K c n m : ℕ}

/-- A sufficient condition independent of the size of the target sum.
Positive multiplicities are monotone. No comparison of y 0 and y 1 is used. -/
theorem enough_zeros (pk : 1 ≤ K) (kc : K ≤ c)
    (y : ℕ → ℕ) (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (room : (K-2)*(m-1) ≤ y 0) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (PositiveBlocks.weight_total K y).trans wt
  have t := (PositiveBlocks.mass_total K y).trans mass
  have pc : 0< c := by omega
  obtain ⟨F,hF,eF⟩ := ((PositiveBlocks.positive_all c pc).small kc y down
    (dvd_of_mul_right_eq m w.symm)).index pc w
  obtain ⟨G,hG,eG,size⟩ := lengths pk (fun _ hx => band_mem hx) F hF eF t room
  let z := fun i => n-(G i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← eG,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    omega
  refine ⟨fun i => G i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with hv|hv
    · have vg : v ∈ band K y := by
        rw [← eG];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (band_mem vg).2
    · have := (Multiset.mem_replicate.mp hv).2;omega
  · simp [Multiset.sum_replicate,hG]
  · rw [sum_add_distrib,eG,Fill.pool,total,PositiveBlocks.split]

theorem sparse (pk : 1 ≤ K) (kc : K ≤ c) (kn : 2*K ≤ n+2)
    (y : ℕ → ℕ) (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (few : y 1 ≤ m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  apply enough_zeros pk kc y hy mass wt
  by_cases tiny : K ≤ 2
  · rw [Nat.sub_eq_zero_of_le tiny,zero_mul]
    exact Nat.zero_le _
  have upper (i) (hi : i ∈ range K) : y (i+1) ≤ m := by
    have le := mem_range.mp hi
    clear hi
    induction i with
    | zero => exact few
    | succ i ih => exact (hy (i+1) (by omega) le).trans (ih (by omega))
  have cap := sum_le_sum upper
  rw [sum_const,card_range,smul_eq_mul] at cap
  rw [sum_range_succ'] at mass
  have bd := Nat.mul_le_mul_right m (show K-2+K≤ n by omega)
  rw [Nat.add_mul] at bd
  have := Nat.mul_le_mul_left (K-2) (show m-1≤ m by omega)
  omega
end BlockTrade

/-!
A reserve of m copies of each of two values with difference d can
decrease a spread s+d to s whenever 1 ≤ d ≤ s. The spread is the
difference of the largest and smallest row sums. No mean is prescribed.

Liuning Peng with OpenAI Codex. The use of adjacent pairs for the
integer problem comes from @Alex-Bouchet's reduction R2. Here the two
values may be farther apart, and we control pairwise differences.
-/
namespace Reserves
open Finset
private abbrev Bag := Multiset ℕ
variable {s d m : ℕ}

private def Spread (s : ℕ) (f : Fin m → ℕ) := ∀ i j, f i ≤ f j+s

lemma change (F G : Fin m → ℕ) (i j : Fin m) (ne : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → G k = F k) :
    (∑ k, G k) + F i + F j = (∑ k, F k) + G i + G j := by
  have term (k : Fin m) :
      G k + (if k=i then F i else 0) + (if k=j then F j else 0) =
      F k + (if k=i then G i else 0) + (if k=j then G j else 0) := by
    by_cases ki : k=i
    · subst k;simp [ne, add_comm]
    by_cases kj : k=j
    · subst k;simp [ne.symm, add_comm]
    simp [ki,kj,same k ki kj]
  simpa [sum_add_distrib] using sum_congr (s₁:=univ) rfl fun k _ => term k

/-- Assign two items to each row so that no transfer of a large item
can improve the sum of squares. -/
private lemma stationary (f : Fin m → ℕ) (pd : 1 ≤ d) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ 2) ∧ ∑ i, k i=m ∧
      ∀ i j, 1 ≤ k i → k j ≤ 1 → f i + d*k i ≤ f j + d*k j+d := by
  classical
  let energy (k : Fin m → ℕ) := ∑ i, (f i + d*k i)^2
  let H := fun z => ∃ k : Fin m → ℕ, (∀ i, k i ≤ 2) ∧ ∑ i, k i=m ∧ energy k=z
  have ex : ∃ z, H z := ⟨_,fun _ => 1, fun _ => by exact (by decide : (1:ℕ) ≤ 2),by simp,rfl⟩
  obtain ⟨k,hk,mass,best⟩ := Nat.find_spec ex
  refine ⟨k,hk,mass,?_⟩
  intro i j pi sj
  by_contra! bad
  have ne : i ≠ j := by intro e; subst i;omega
  let r := fun l => if l=i then k l-1 else if l=j then k l+1 else k l
  have hi : r i+1=k i := by simp [r];omega
  have hj : r j=k j+1 := by simp [r,ne.symm]
  have same (l) (li : l ≠ i) (lj : l ≠ j) : r l = k l := by simp [r,li,lj]
  have ok (l) : r l ≤ 2 := by
    by_cases li : l=i
    · subst l;have := hk i;omega
    by_cases lj : l=j
    · subst l;omega
    rw [same l li lj];exact hk l
  have card : ∑ l, r l=m := by have := change k r i j ne same;omega
  have lb : energy k ≤ energy r := by
    rw [best];exact Nat.find_min' ex ⟨r,ok,card,rfl⟩
  have t := change (fun l => (f l + d*k l)^2) (fun l => (f l + d*r l)^2)
    i j ne (fun l li lj => by rw [same l li lj])
  unfold energy at lb
  have step : (f i + d*k i)^2 + (f j + d*k j)^2 ≤
      (f i + d*r i)^2 + (f j + d*r j)^2 := by omega
  rw [← hi,Nat.mul_succ] at step bad
  rw [hj,Nat.mul_succ d (k j)] at step
  have gain := Nat.mul_lt_mul_of_pos_left bad (show 0 < d from pd)
  nlinarith only [step,gain]

private lemma ends (k : Fin m → ℕ) (hk : ∀ i, k i ≤ 2) (mass : ∑ i, k i=m) :
    (∀ i, k i=0 → ∃ j, k j=2) ∧ (∀ i, k i=2 → ∃ j, k j=0) := by
  constructor
  · intro i z
    by_contra! missing
    have small (l : Fin m) (_ : l ∈ univ) : k l ≤ 1 := by
      have := hk l;have := missing l;omega
    have h := sum_lt_sum small ⟨i,mem_univ _,by omega⟩
    simp [mass] at h
  · intro i z
    by_contra! missing
    have large (l : Fin m) (_ : l ∈ univ) : 1 ≤ k l := by
      have := missing l;omega
    have h := sum_lt_sum large ⟨i,mem_univ _,by omega⟩
    simp [mass] at h

theorem allocate (f : Fin m → ℕ) (pd : 1 ≤ d) (ds : d ≤ s) (le : Spread (s+d) f) :
    ∃ k : Fin m → ℕ, (∀ i, k i ≤ 2) ∧ ∑ i, k i=m ∧ Spread s (fun i => f i+d*k i) := by
  obtain ⟨k,hk,mass,stable⟩ := stationary f pd
  obtain ⟨hi,lo⟩ := ends k hk mass
  refine ⟨k,hk,mass,?_⟩
  intro i j
  change f i + d*k i ≤ f j + d*k j+s
  have ij := le i j
  have ci := hk i
  have cj := hk j
  by_cases low : k i=0
  · by_cases no : k j=0
    · obtain ⟨l,el⟩ := hi i low
      have st := stable l j (by omega) (by omega)
      have := le i l
      rw [el,no,mul_zero,mul_two] at st
      rw [low,no,mul_zero];omega
    · have bd := Nat.mul_le_mul_left d (show 1 ≤ k j by omega)
      rw [mul_one] at bd
      rw [low,mul_zero];omega
  by_cases high : k j=2
  · by_cases top : k i=2
    · obtain ⟨l,el⟩ := lo j high
      have st := stable i l (by omega) (by omega)
      have := le l j
      rw [top,el,mul_zero,mul_two] at st
      rw [top,high,mul_two];omega
    · have bd := Nat.mul_le_mul_left d (show k i ≤ 1 by omega)
      rw [mul_one] at bd
      rw [high,mul_two];omega
  have := stable i j (by omega) (by omega)
  omega

/-- Adding exactly m copies of A shrinks an arbitrary spread t to s.
The entries of A may be redistributed freely between the m rows. -/
private def Adjust (m : ℕ) (A : Bag) (s t : ℕ) : Prop :=
  ∀ n : ℕ, ∀ F : Fin m → Bag, (∀ i, (F i).card=n) → Spread t (fun i => (F i).sum) →
    ∃ G : Fin m → Bag, (∀ i, (G i).card=n+A.card) ∧
      ∑ i, G i=(∑ i, F i)+m • A ∧ Spread s (fun i => (G i).sum)

variable {t u r : ℕ} {A B : Bag}

lemma Adjust.keep (m : ℕ) (A : Bag) (s : ℕ) : Adjust m A s s := by
  intro n F sz sp
  refine ⟨fun i => F i + A,fun i => by rw [Multiset.card_add,sz],?_,?_⟩
  · rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin]
  · intro i j
    change (F i + A).sum ≤ (F j+A).sum+s
    rw [Multiset.sum_add,Multiset.sum_add]
    have := sp i j;dsimp only at this;omega

lemma Adjust.down (h : Adjust m A s t) (rt : r ≤ t) : Adjust m A s r := by
  intro n F sz sp
  apply h n F sz
  intro i j;have := sp i j;omega

lemma Adjust.join (a : Adjust m A s t) (b : Adjust m B t u) : Adjust m (A+B) s u := by
  intro n F sz sp
  obtain ⟨G,cg,eg,dg⟩ := b n F sz sp
  obtain ⟨H,ch,eh,dh⟩ := a _ G cg dg
  refine ⟨H,fun i => by rw [ch,Multiset.card_add];omega,?_,dh⟩
  rw [eh,eg,nsmul_add];ac_rfl

lemma Adjust.pair (m a : ℕ) (pd : 1 ≤ d) (ds : d ≤ s) :
    Adjust m ({a} + {a+d}) s (s+d) := by
  intro n F sz sp
  obtain ⟨k,hk,total,small⟩ := allocate (fun i => (F i).sum) pd ds sp
  let l := fun i => 2-k i
  have cnt (i) : l i + k i = 2 := Nat.sub_add_cancel (hk i)
  have tl : ∑ i, l i=m := by
    have eq := sum_congr (s₁:=univ) rfl fun i _ => cnt i
    rw [sum_add_distrib,total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
    omega
  let G := fun i => F i + Multiset.replicate (l i) a + Multiset.replicate (k i) (a+d)
  refine ⟨G,?_,?_,?_⟩
  · intro i
    simp only [G,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,sz]
    have := cnt i;omega
  · unfold G
    rw [sum_add_distrib,sum_add_distrib,Fill.pool,Fill.pool,tl,total,nsmul_add,
      Multiset.nsmul_singleton,Multiset.nsmul_singleton,add_assoc]
  · have val (i) : (G i).sum = (F i).sum + d*k i + 2*a := by
      simp only [G,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul]
      nlinarith only [congrArg (fun r => r*a) (cnt i)]
    intro i j;change (G i).sum ≤ (G j).sum+s
    rw [val,val]
    have := small i j;dsimp only at this;omega
end Reserves

/-!
A sorted batch of m entries is assigned to m rows in opposite order of
current sums. The whole construction keeps a bound on the spread in every
intermediate partition. Liuning Peng with OpenAI Codex.
-/
namespace Reserves
open Finset
variable {m w t : ℕ} {A X : Bag}

private def column (z : Fin m → ℕ) : Bag := ∑ i, ({z i} : Bag)

private lemma list_column (l : List ℕ) : column l.get = ↑l := by
  have h := Multiset.sum_map_singleton (l : Bag)
  rw [Multiset.map_coe,Multiset.sum_coe,← List.ofFn_get l,List.map_ofFn,List.sum_ofFn] at h
  simpa [column,List.ofFn_get,Function.comp_def] using h

private lemma index_column (len : A.card=m) : ∃ z : Fin m → ℕ, column z=A := by
  have l : A.toList.length=m := by simpa using len
  clear len
  subst m
  exact ⟨_,(list_column A.toList).trans (Multiset.coe_toList _)⟩

lemma assign (len : A.card=m) (small : ∀ a ∈ A, ∀ b ∈ A, a ≤ b+w)
    (f : Fin m → ℕ) (sp : Spread w f) :
    ∃ z : Fin m → ℕ, column z=A ∧ Spread w (fun i => f i+z i) := by
  classical
  let H (x) := ∃ z : Fin m → ℕ, column z=A ∧ ∑ i, f i*z i=x
  have ex : ∃ x, H x := by
    obtain ⟨z,hz⟩ := index_column len
    exact ⟨_,z,hz,rfl⟩
  obtain ⟨z,hz,ez⟩ := Nat.find_spec ex
  have mem (i) : z i ∈ A := by
    rw [← hz];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,by simp⟩
  refine ⟨z,hz,?_⟩
  intro i j
  have s := sp i j
  have r := small _ (mem i) _ (mem j)
  by_contra! bad
  have fi : f j < f i := by omega
  have zi : z j < z i := by omega
  have ne : i≠j := by intro e;subst i;omega
  let x := fun k => if k=i then z j else if k=j then z i else z k
  have xi : x i=z j := by simp [x]
  have xj : x j=z i := by simp [x,ne.symm]
  have same (k) (ki : k≠i) (kj : k≠j) : x k=z k := by simp [x,ki,kj]
  have col : column x=A := by
    rw [← hz]
    let S := (univ.erase i).erase j
    have st : ∑ k ∈ S, ({x k} : Bag) = ∑ k ∈ S, ({z k} : Bag) := by
      apply sum_congr rfl
      intro k hk
      rw [same _ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    have split (a : Fin m → ℕ) :
        column a = ({a i} : Bag)+({a j}+∑ k ∈ S, ({a k} : Bag)) := by
      unfold S
      rw [add_sum_erase _ (fun k => ({a k} : Bag)) (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),add_sum_erase _ (fun k => ({a k} : Bag)) (mem_univ i)]
      rfl
    rw [split x,split z,xi,xj,st];ac_rfl
  have best := Nat.find_min' ex (m:=∑ k, f k*x k) ⟨x,col,rfl⟩
  have e := change (fun k => f k*z k) (fun k => f k*x k) i j ne
    (fun k ki kj => by rw [same k ki kj])
  rw [xi,xj,ez] at e
  have strict : f j*z i + f i*z j < f i*z i + f j*z j := by
    have a := Nat.mul_lt_mul_of_pos_right fi (show 0 < z i-z j by omega)
    have b : z i-z j+z j=z i := by omega
    nlinarith only [a,congrArg (fun t => f i*t) b,congrArg (fun t => f j*t) b]
  omega

private def Window (m w : ℕ) (X : Bag) :=
  ∀ a ∈ X, ∀ b ∈ X, a+w< b → m < (X.filter (fun i => a< i ∧ i< b)).card

private lemma misses (U : Bag) {a b : ℕ} (none : ∀ i ∈ U, ¬(a< i ∧ i< b)) :
    U.filter (fun i => a< i ∧ i< b) = 0 := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons i U ih =>
    have ni := none i (by simp)
    have h := ih (fun j hj => none j (by simp [hj]))
    rw [Multiset.filter_cons,if_neg ni,h,zero_add]

/-- Removing the m least entries gives one bounded column and leaves
the same condition available for all further batches. -/
lemma peel (size : m ≤ X.card) (win : Window m w X) :
    ∃ U V : Bag, X=U+V ∧ U.card=m ∧ (∀ a ∈ U, ∀ b ∈ U, a≤ b+w) ∧ Window m w V := by
  let l := X.sort (· ≤ ·)
  let U := (↑(l.take m) : Bag)
  let V := (↑(l.drop m) : Bag)
  have e : X=U+V := by
    unfold U V;rw [Multiset.coe_add,List.take_append_drop];exact (Multiset.sort_eq _ _).symm
  have les : ∀ i ∈ U, ∀ j ∈ V, i ≤ j := by
    have p : (l.take m ++ l.drop m).Pairwise (· ≤ ·) := by
      rw [List.take_append_drop]; exact Multiset.pairwise_sort _ _
    exact (List.pairwise_append.mp p).2.2
  have nc : U.card=m := by simp [U,l,List.length_take,min_eq_left size]
  refine ⟨U,V,e,nc,?_,?_⟩
  · intro a ha b hb
    by_contra! bad
    have h := win b (by rw [e];simp [hb]) a (by rw [e];simp [ha]) bad
    have z := misses (a:=b) (b:=a) V fun i hi => by have := les a ha i hi;omega
    rw [e,Multiset.filter_add,z,add_zero,← nc] at h
    exact (not_le_of_gt h) (Multiset.card_le_card (Multiset.filter_le _ _))
  · intro a ha b hb bad
    have h := win a (by rw [e];simp [ha]) b (by rw [e];simp [hb]) bad
    have z := misses (a:=a) (b:=b) U fun i hi => by have := les i hi a ha;omega
    rwa [e,Multiset.filter_add,z,zero_add] at h

theorem chunks (len : X.card = t*m) (win : Window m w X) :
    ∃ F : Fin m → Bag, (∀ i, (F i).card=t) ∧ ∑ i, F i=X ∧ Spread w (fun i => (F i).sum) := by
  induction t generalizing X with
  | zero =>
    have e := Multiset.card_eq_zero.mp (show X.card=0 by simpa using len)
    exact ⟨fun _ => 0,by simp,by simp [e],by intro i j; simp⟩
  | succ t ih =>
    rw [Nat.succ_mul] at len
    obtain ⟨U,V,e,nu,diam,rest⟩ := peel (by omega) win
    rw [e,Multiset.card_add] at len
    obtain ⟨F,nf,ef,sf⟩ := ih (by omega) rest
    obtain ⟨z,ez,sz⟩ := assign nu diam _ sf
    refine ⟨fun i => F i+{z i},fun i => by simp [nf],?_,?_⟩
    · unfold column at ez
      rw [sum_add_distrib,ef,ez,add_comm,e]
    · intro i j
      change (F i+{z i}).sum ≤ (F j+{z j}).sum + w
      rw [Multiset.sum_add,Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton]
      exact sz i j

end Reserves

/-!
Full batches of labels in a decreasing inventory.
Liuning Peng with OpenAI Codex. Group four successive labels into
two disjoint pairs of difference two. One adjacent pair suffices to
start the construction, at a loss of at most one unit of capacity.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {m s k u v : ℕ} {A B : Bag}

private structure Grow (m : ℕ) (A : Bag) (u : ℕ) : Prop where
  wide : ∀ s, 2 ≤ s → Adjust m A s (s+u)
  start : 1 ≤ u → Adjust m A 1 (max 2 u)

lemma Grow.zero (m : ℕ) (A : Bag) : Grow m A 0 :=
  ⟨fun s _ => Adjust.keep m A s,by omega⟩

lemma Grow.join (a : Grow m A u) (b : Grow m B v) : Grow m (A+B) (u+v) := by
  constructor
  · intro s hs
    rw [← add_assoc]
    exact (a.wide s hs).join (b.wide _ (by omega))
  · intro hv
    by_cases pos : 1 ≤ u
    · exact ((a.start pos).join (b.wide _ (by omega))).down (by omega)
    · rw [add_comm A B]
      exact ((b.start (by omega)).join (a.wide _ (by omega))).down (by omega)

lemma Grow.copies (a : Grow m A u) (t : ℕ) : Grow m (t • A) (t*u) := by
  induction t with
  | zero => rw [zero_mul];exact Grow.zero _ _
  | succ t ih => rw [succ_nsmul,Nat.succ_mul];exact ih.join a

private def run (k : ℕ) : Bag := ∑ i ∈ range (k+1), ({i} : Bag)

lemma four (m x : ℕ) (hs : 2 ≤ s) :
    Adjust m (({x} : Bag)+{x+1}+{x+2}+{x+3}) s (s+4) := by
  have z := (Adjust.pair (s:=s) (d:=2) m x (by omega) hs).join
    (Adjust.pair (s:=s+2) (d:=2) m (x+1) (by omega) (by omega))
  rw [show x+1+2=x+3 by omega] at z
  rw [show ({x} : Bag)+{x+1}+{x+2}+{x+3}=({x}+{x+2})+({x+1}+{x+3}) by ac_rfl]
  exact z

lemma extend_four (h : Grow m A u) (pu : 1 ≤ u) (x : ℕ) :
    Grow m (A+(({x} : Bag)+{x+1}+{x+2}+{x+3})) (u+4) := by
  constructor
  · intro s hs
    rw [← Nat.add_assoc]
    exact (h.wide s hs).join (four m x (by omega))
  · intro _
    exact ((h.start pu).join (four m x (by omega))).down (by omega)

lemma run_grow (m k : ℕ) : Grow m (run k) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases big : 5≤ k
    · let u := k-4
      have eq : k=u+4 := by unfold u;omega
      have e : run k = run u + (({u+1} : Bag)+{u+1+1}+{u+1+2}+{u+1+3}) := by
        unfold run
        rw [eq,show u+4+1=u+1+1+1+1+1 by omega,
          sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
        rw [show u+1+2=u+1+1+1 by omega,show u+1+3=u+1+1+1+1 by omega]
        simp only [add_assoc]
      rw [e,eq]
      exact extend_four (ih u (by omega)) (by omega) (u+1)
    have first (s) (ps : 1 ≤ s) : Adjust m (({0} : Bag)+{1}) s (s+1) :=
      Adjust.pair m 0 le_rfl ps
    have tiny : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases tiny with rfl|rfl|rfl|rfl|rfl
    · exact Grow.zero m _
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      exact ⟨fun s _ => first s (by omega),fun _ => first 1 le_rfl⟩
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      constructor
      · intro s hs
        rw [show ({0} : Bag)+{1}+{2}=({0}+{2})+{1} by ac_rfl]
        exact (Adjust.pair (d:=2) m 0 (by omega) hs).join (Adjust.keep m {1} _)
      · intro _
        exact (first 1 le_rfl).join (Adjust.keep m {2} _)
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      constructor
      · intro s hs; exact (four m 0 hs).down (by omega)
      · intro _
        rw [add_assoc (({0} : Bag)+{1})]
        exact (first 1 le_rfl).join (Adjust.pair (d:=1) m 2 le_rfl (by omega))
    · simp only [run,sum_range_succ,sum_range_zero,zero_add]
      constructor
      · intro s hs
        exact (four m 0 hs).join (Adjust.keep m {4} _)
      · intro _
        rw [show ({0} : Bag)+{1}+{2}+{3}+{4}=(({0}+{1})+({2}+{4}))+{3} by ac_rfl]
        exact ((first 1 le_rfl).join (Adjust.pair (d:=2) m 2 (by omega) le_rfl)).join
          (Adjust.keep m {3} _)

lemma multiset_card (k : ℕ) (q : ℕ → ℕ) :
    (countMultiset k q).card = ∑ i ∈ range (k+1), q i := by
  simp only [countMultiset,Multiset.card_sum,Multiset.card_replicate]

lemma scale_sum (t : ℕ) (S : Finset ℕ) (f : ℕ → Bag) :
    t • (∑ i ∈ S, f i) = ∑ i ∈ S, t • f i := by
  induction t with
  | zero => simp
  | succ t ih => simp only [succ_nsmul,ih,sum_add_distrib]

lemma runs (m k : ℕ) (q : ℕ → ℕ) (dec : ∀ i, i< k → q (i+1) ≤ q i) :
    Grow m (countMultiset k q) ((countMultiset k q).card - q 0) := by
  induction k generalizing q with
  | zero =>
    rw [multiset_card,sum_range_succ,sum_range_zero,zero_add,Nat.sub_self]
    exact Grow.zero _ _
  | succ k ih =>
    let t := q (k+1)
    let f := fun i => q i - t
    have down (i) (hi : i< k) : f (i+1) ≤ f i := Nat.sub_le_sub_right (dec i (by omega)) _
    have bottom (i) (hi : i ≤ k+1) : t ≤ q i := by
      have d (j) (ij : i≤ j) (jk : j≤ k+1) : q j ≤ q i := by
        induction j, ij using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ hj => exact (dec j (by omega)).trans (hj (by omega))
      exact d _ hi le_rfl
    have e : countMultiset (k+1) q = countMultiset k f + t • run (k+1) := by
      unfold countMultiset run
      rw [sum_range_succ,sum_range_succ (fun i => ({i} : Bag)),nsmul_add,
        Multiset.nsmul_singleton,← add_assoc]
      congr 1
      rw [scale_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [Multiset.nsmul_singleton,← Multiset.replicate_add]
      unfold f;rw [Nat.sub_add_cancel (bottom i (by have := mem_range.mp hi;omega))]
    have lc : f 0 ≤ (countMultiset k f).card := by
      rw [multiset_card]
      exact single_le_sum (f:=f) (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have z : (t • run (k+1)).card = t*(k+1)+t := by
      rw [Multiset.card_nsmul]
      simp only [run,Multiset.card_sum,Multiset.card_singleton,sum_const,card_range,
        smul_eq_mul,mul_one]
      ring
    have a := bottom 0 (by omega)
    have c : f 0+t=q 0 := Nat.sub_add_cancel a
    rw [e,Multiset.card_add,z,show (countMultiset k f).card+(t*(k+1)+t)-q 0 =
        (countMultiset k f).card-f 0+t*(k+1) by omega]
    exact (ih f down).join ((run_grow m (k+1)).copies t)
end Reserves

/-!
The histogram of remainders has fewer than m copies at each label.
If it fills t columns of m entries, each sorted column has span at
most K+2−t. Liuning Peng with OpenAI Codex.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {m t K n c : ℕ}

lemma member {y : ℕ → ℕ} {v : ℕ} (mem : v ∈ countMultiset K y) : v ≤ K := by
  obtain ⟨w,hw,eq⟩ := Multiset.mem_sum.mp mem
  have := mem_range.mp hw
  have := (Multiset.mem_replicate.mp eq).2
  omega

private lemma filter_card (K : ℕ) (r : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((countMultiset K r).filter p).card = ∑ i ∈ (range (K+1)).filter p, r i := by
  let h : Bag →+ Bag := {
    toFun := Multiset.filter p
    map_zero' := by simp
    map_add' := fun _ _ => Multiset.filter_add _ _ _ }
  change (h (countMultiset K r)).card = _
  rw [countMultiset,map_sum,Multiset.card_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (r i) i).filter p).card = _
  by_cases pi : p i
  · rw [Multiset.filter_eq_self.mpr (by
      intro x hx;rw [(Multiset.mem_replicate.mp hx).2];exact pi),if_pos pi,Multiset.card_replicate]
  · rw [if_neg pi]
    induction r i with
    | zero => simp
    | succ j ih => rw [Multiset.replicate_succ,Multiset.filter_cons,if_neg pi];exact ih

lemma remainder_window (r : ℕ → ℕ) (small : ∀ i, r i< m)
    (total : (countMultiset K r).card=t*m) :
    Window m (K+2-t) (countMultiset K r) := by
  intro a ha b hb gap
  have bk := member hb
  let p (i : ℕ) := a< i ∧ i< b
  let S := (range (K+1)).filter (fun i => ¬p i)
  have mid : (range (K+1)).filter p = Ico (a+1) b := by
    ext i;rw [mem_filter,mem_range,mem_Ico];unfold p;omega
  have num : b-a-1 + S.card = K+1 := by
    have e := card_filter_add_card_filter_not (s:=range (K+1)) p
    rw [mid,Nat.card_Ico,card_range] at e
    change b-(a+1) + S.card = _ at e
    omega
  have lt : ∑ i ∈ S, r i < S.card*m := by
    have mem : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold p;omega⟩
    have h := sum_lt_sum (s:=S) (f:=r) (g:=fun _ => m) (fun i _ => (small i).le)
      ⟨0,mem,small 0⟩
    rwa [sum_const,smul_eq_mul] at h
  have enough := Nat.mul_le_mul_right m (show S.card+1 ≤ t by omega)
  rw [Nat.succ_mul] at enough
  have split : (∑ i ∈ (range (K+1)).filter p, r i) + (∑ i ∈ S, r i) = t*m := by
    unfold S
    rw [sum_filter_add_sum_filter_not,← multiset_card,total]
  change m < ((countMultiset K r).filter p).card
  rw [filter_card];omega

lemma distribute_batches (m K : ℕ) (y : ℕ → ℕ) :
    let q i := y i / m
    let r i := y i % m
    countMultiset K y = countMultiset K r + m • countMultiset K q := by
  intro q r
  unfold countMultiset
  rw [scale_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Multiset.nsmul_replicate,← Multiset.replicate_add]
  unfold r q
  rw [add_comm,Nat.div_add_mod]

lemma exact_of_spread (F : Fin m → Bag) (sp : Spread 1 (fun i => (F i).sum))
    (wt : ∑ i, (F i).sum = c*m) : ∀ i, (F i).sum=c := by
  have mean : ∑ i, (F i).sum = ∑ _i : Fin m, c := by
    rw [wt,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  intro i
  by_contra ne
  rcases lt_or_gt_of_ne ne with lo|hi
  · have h (j : Fin m) (_ : j ∈ univ) : (F j).sum≤ c := by have := sp j i;dsimp only at this;omega
    exact (ne_of_lt (sum_lt_sum h ⟨i,mem_univ _,lo⟩)) mean
  · have h (j : Fin m) (_ : j ∈ univ) : c≤(F j).sum := by have := sp i j;dsimp only at this;omega
    exact (ne_of_lt (sum_lt_sum h ⟨i,mem_univ _,hi⟩)) mean.symm

/-- The reserve only needs a small number of full constant-zero rows.
Equivalently at least K+2 slots per row remain after removing all complete
batches of zeros. -/
theorem available (hm : 1 ≤ m) (y : ℕ → ℕ)
    (down : ∀ v, v< K → y (v+1) ≤ y v)
    (mass : ∑ v ∈ range (K+1), y v=n*m)
    (wt : ∑ v ∈ range (K+1), v*y v=c*m)
    (room : y 0/m + K + 2 ≤ n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  let q i := y i / m
  let r i := y i % m
  let A := countMultiset K q
  let X := countMultiset K r
  have split : countMultiset K y = X + m • A := distribute_batches m K y
  have size := (multiset_card K y).trans mass
  rw [split,Multiset.card_add,Multiset.card_nsmul,mul_comm m] at size
  have le : A.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hm;omega
  let t := n - A.card
  have tx : t + A.card=n := Nat.sub_add_cancel le
  have len : X.card=t*m := by
    have s : t*m+A.card*m=n*m := by rw [← Nat.add_mul,tx]
    omega
  have win := remainder_window r (fun i => Nat.mod_lt _ hm) len
  obtain ⟨F,cf,ef,sf⟩ := chunks len win
  have sorted (i) (hi : i< K) : q (i+1)≤ q i := Nat.div_le_div_right (down i hi)
  have grow : Grow m A (A.card-q 0) := runs m _ _ sorted
  change q 0 + K + 2 ≤ n at room
  have lift : Adjust m A 1 (K+2-t) := by
    by_cases ok : 1 ≤ A.card-q 0
    · exact (grow.start ok).down (by omega)
    · exact (Adjust.keep _ _ _).down (by omega)
  obtain ⟨G,cg,eg,sg⟩ := lift t F cf sf
  rw [ef,← split] at eg
  have total : ∑ i, (G i).sum = c*m := by
    rw [← Multiset.sum_sum,eg,countMultiset,Multiset.sum_sum]
    simp only [Multiset.sum_replicate,smul_eq_mul]
    rw [← wt]
    apply sum_congr rfl;intro v _;exact mul_comm _ _
  have exactSum := exact_of_spread G sg total
  refine ⟨G,fun i => ⟨(cg i).trans tx,?_,exactSum i⟩,eg⟩
  intro v hv
  apply member (y:=y)
  rw [← eg];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
end Reserves

/-!
Combining two sufficient conditions for exact integer blocks.
Liuning Peng with OpenAI Codex, building on @Alex-Bouchet's positive
partition and adjacent-pair methods. See the individual source files.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks

/-- One of two numerical criteria suffices. Below the first threshold
no bound on the mean is required. -/
theorem alternatives {n K m c : ℕ} (pk : 1 ≤ K) (hm : 1 ≤ m) (kc : K ≤ c)
    (y : ℕ → ℕ) (down : ∀ i, i< K → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (either : (K-2)*(m-1) ≤ y 0 ∨ y 0/m + K+2 ≤ n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  rcases either with high|low
  · exact BlockTrade.enough_zeros pk kc y (fun i _ => down i) mass wt high
  · exact available hm y down mass wt low

theorem scaled {n K m c : ℕ} (pk : 1 ≤ K) (hm : 1 ≤ m) (kc : K ≤ c)
    (y : ℕ → ℕ) (down : ∀ i, i< K → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (lim : (K-2)*(m-1)+(K+1)*m ≤ n*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  apply alternatives pk hm kc y down mass wt
  by_cases high : (K-2)*(m-1) ≤ y 0
  · exact .inl high
  right
  have d := Nat.div_mul_le_self (y 0) m
  have lt : (y 0/m+(K+1))*m < n*m := by rw [Nat.add_mul];omega
  have := Nat.lt_of_mul_lt_mul_right lt
  omega

/-- Original block count, length, sum and inventory. The only added
restriction is 2K ≤ n+1. -/
theorem wide :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → 2*K ≤ n+1 →
    ∀ y : ℕ → ℕ, (∀ i, i< K → y (i+1) ≤ y i) →
      ∑ i ∈ range (K+1), y i=n*m →
      ∑ i ∈ range (K+1), i*y i=c*m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  intro n K m c hn pk hm kc kn y down mass wt
  apply scaled pk hm kc y down mass wt
  have bd := Nat.mul_le_mul_right m (show (K-2)+(K+1)≤ n by omega)
  rw [Nat.add_mul] at bd
  have := Nat.mul_le_mul_left (K-2) (show m-1 ≤ m by omega)
  omega
end Reserves
end Implementation
end OMA.P_DenewadeWide

theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1.H2 := by
  intro n K m c hn wide _ hK hm _ hKc _ _ y _ _ hy mass wt _ _ _
  exact OMA.P_DenewadeWide.Reserves.wide n K m c (by omega) (by omega) (by omega)
    (by omega) (by omega) y hy mass wt
