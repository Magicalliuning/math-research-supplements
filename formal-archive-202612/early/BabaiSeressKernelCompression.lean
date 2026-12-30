import BabaiSeressOrbitQuotients

/-! # Simultaneous short relations for an arbitrarily indexed family of quotients -/

namespace BabaiSeressKernelCompression

open Equiv Equiv.Perm BabaiSeressDiameterTransfer BabaiSeressMarkedKernels BabaiSeressOrbitQuotients
open scoped Classical

variable {H J : Type*} [Group H] [Finite H]

/-- Each subgroup used in the intersection cuts the order by at least two. -/
theorem compress_intersection (N : J → Subgroup H) (K : Subgroup H) :
    ∃ l : List J, 2^l.length ≤ Nat.card K ∧
      ∀ w∈K, (∀ j∈l, w∈N j) → ∀ j, w∈N j := by
  classical
  by_cases done : ∀ w∈K, ∀ j, w∈N j
  · exact ⟨[],by change 1 ≤ Nat.card K; have := Nat.card_pos (α := K); omega,
      fun w hw _ => done w hw⟩
  push Not at done
  obtain ⟨u,hu,j,hj⟩ := done
  let B := K ⊓ N j
  have proper : B < K := lt_of_le_of_ne inf_le_left (fun eq =>
    hj ((show u∈B from eq ▸ hu).2))
  have less : Nat.card B < Nat.card K :=
    Set.ncard_lt_ncard (show (B : Set H) ⊂ (K : Set H) from proper)
  obtain ⟨l,cap,all⟩ := compress_intersection N B
  obtain ⟨q,eq⟩ := Subgroup.card_dvd_of_le proper.le
  have two : 2≤q := by
    by_contra! small
    interval_cases q <;> simp_all
  refine ⟨j::l,?_,fun w hw fixes => all w ⟨hw,fixes j (by simp)⟩
    (fun i hi => fixes i (List.mem_cons_of_mem _ hi))⟩
  calc
    2^(j::l).length = 2^l.length * 2 := by simp [pow_succ]
    _ ≤ Nat.card B * q := Nat.mul_le_mul cap two
    _ = Nat.card K := eq.symm
termination_by Nat.card K

variable {G : Type*} [Group G] {S : Set G}

omit [Finite H] in
/-- A faithful degree-`n` action makes the logarithmic term at most `n²`. -/
theorem log_order_le_degree_sq {X : Type*} [Fintype X] (f : H →* Perm X)
    (faith : Function.Injective f) : Nat.log 2 (Nat.card H) ≤ (Fintype.card X)^2 := by
  let n := Fintype.card X
  have size : Nat.card H ≤ 2^(n^2) := calc
    _ ≤ Nat.card (Perm X) := Nat.card_le_card_of_injective _ faith
    _ = n.factorial := by rw [Nat.card_eq_fintype_card,Fintype.card_perm]
    _ ≤ n^n := n.factorial_le_pow
    _ ≤ (2^n)^n := Nat.pow_le_pow_left n.lt_two_pow_self.le _
    _ = _ := by rw [← pow_mul,sq]
  exact (Nat.log_mono_right size).trans_eq (Nat.log_pow (by decide) _)

/-- Only the logarithm of the sample-group order enters, even when there are
infinitely many coordinate maps. The bound measures original word length. -/
theorem simultaneous_relation (act : H →* G) (mark : H →* Mark) {D L : ℕ}
    (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S D (act h))
    (N : J → Subgroup H) [∀ j, (N j).Normal]
    (each : ∀ j, ∃ w∈N j, mark w≠1 ∧ Short S L (act w)) :
    ∃ w : H, (∀ j, w∈N j) ∧ mark w≠1 ∧
      Short S (4*(1+Nat.log 2 (Nat.card H))^2*(L+2*D)) (act w) := by
  obtain ⟨l,cap,all⟩ := compress_intersection N ⊤
  have size : l.length ≤ Nat.log 2 (Nat.card H) := by
    apply Nat.le_log_of_pow_le (by decide)
    exact cap.trans (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ (⊤ : Subgroup H)))))
  by_cases pos : 0<l.length
  · let sel (i : Fin l.length) := N (l.get i)
    let : ∀ i, (sel i).Normal := fun i => inferInstanceAs (N (l.get i)).Normal
    obtain ⟨w,hw,wn,wc⟩ := intersect_kernels act mark pos lifts sel (fun i => each (l.get i))
    refine ⟨w,all w trivial (fun j hj => ?_),wn,short_mono ?_ wc⟩
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
      exact hi ▸ hw i
    · gcongr
      omega
  · have empty : l=[] := List.length_eq_zero_iff.mp (by omega)
    have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
    obtain ⟨a,an⟩ := exists_ne (1 : Mark)
    obtain ⟨w,hm,wc⟩ := lifts a
    refine ⟨w,all w trivial (by simp [empty]),hm ▸ an,short_mono ?_ wc⟩
    have posFactor : 0 < 4*(1+Nat.log 2 (Nat.card H))^2 := by positivity
    exact (show D≤L+2*D by omega).trans (Nat.le_mul_of_pos_left _ posFactor)

/-- An individual coordinate of order `s` costs at most `60*s` sample
letters. The product of the coordinate orders can be arbitrarily large. -/
theorem bounded_quotient_relations (act : H →* G) (mark : H →* Mark) {T : Set H}
    {D K s : ℕ} (gen : Subgroup.closure T=⊤) (letters : ∀ t∈T, Short S K (act t))
    (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S D (act h))
    (Q : J → Type*) [∀ j, Group (Q j)] [∀ j, Fintype (Q j)]
    (model : ∀ j, H →* Q j) (size : ∀ j, Fintype.card (Q j) ≤ s)
    (mismatch : ∀ j, ¬(model j).ker ≤ mark.ker) :
    ∃ w : H, (∀ j, model j w=1) ∧ mark w≠1 ∧
      Short S (4*(1+Nat.log 2 (Nat.card H))^2*(K*(60*s)+2*D)) (act w) := by
  have card : Fintype.card Mark=60 := by
    rw [card_alternatingGroup,Fintype.card_fin]; decide
  apply simultaneous_relation act mark lifts (fun j => (model j).ker)
  intro j
  obtain ⟨w,eq,wn,wc⟩ := short_local_relation act mark (model j) gen letters (mismatch j)
  rw [card] at wc
  exact ⟨w,eq,wn,short_mono (Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ (size j))) wc⟩

/-- A direct product with any finite tail detected by small quotients admits
a short pure mark. The number of quotient maps is unrestricted. -/
theorem pure_of_small_quotients {P : Type*} [Group P] [Finite P] {T : Set (Mark × P)}
    (gen : Subgroup.closure T=⊤) {s : ℕ} (Q : J → Type*) [∀ j, Group (Q j)]
    [∀ j, Fintype (Q j)] (f : ∀ j, P →* Q j) (size : ∀ j, Fintype.card (Q j) ≤ s)
    (separate : ∀ p : P, (∀ j, f j p=1) → p=1) :
    ∃ a : Mark, a≠1 ∧
      Short T (4*(1+Nat.log 2 (Nat.card (Mark × P)))^2*(60*s+118)) (a,1) := by
  let mark := MonoidHom.fst Mark P
  let proj := MonoidHom.snd Mark P
  let : MulAction (Mark × P) Mark := MulAction.compHom Mark mark
  have lifts (a : Mark) : ∃ w : Mark × P, mark w=a ∧ Short T 59 w := by
    obtain ⟨w,wc,hit⟩ := short_transporter_pred gen (1 : Mark) (a,(1 : P))
    change mark w*1=a*1 at hit
    have card : Fintype.card Mark=60 := by rw [card_alternatingGroup,Fintype.card_fin]; decide
    exact ⟨w,by simpa using hit,by simpa only [card] using wc⟩
  have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨b,bn⟩ := exists_ne (1 : Mark)
  have mismatch (j : J) : ¬ ((f j).comp proj).ker ≤ mark.ker := by
    intro inc
    have kill : (b,(1 : P))∈((f j).comp proj).ker := map_one (f j)
    exact bn (inc kill)
  obtain ⟨w,hw,wn,wc⟩ := bounded_quotient_relations (MonoidHom.id (Mark × P)) mark gen
    (D := 59) (K := 1) (fun t ht => short_generator ht) lifts Q (fun j => (f j).comp proj) size mismatch
  have eq : w=(w.1,1) := Prod.ext rfl (separate _ hw)
  refine ⟨w.1,wn,?_⟩
  rw [← eq]
  simpa only [MonoidHom.id_apply,one_mul] using wc

/-- For a nontrivial simple tail, any family detecting every element must
contain an injective coordinate. This records the boundary of the size bound. -/
theorem simple_tail_needs_large_quotient {P : Type*} [Group P] [IsSimpleGroup P]
    (Q : J → Type*) [∀ j, Group (Q j)] [∀ j, Finite (Q j)]
    (f : ∀ j, P →* Q j) (separate : ∀ p : P, (∀ j, f j p=1) → p=1) :
    ∃ j, Function.Injective (f j) ∧ Nat.card P ≤ Nat.card (Q j) := by
  obtain ⟨p,hp⟩ := exists_ne (1 : P)
  obtain ⟨j,hj⟩ := not_forall.mp (fun all => hp (separate p all))
  have bot := (f j).normal_ker.eq_bot_or_eq_top.resolve_right (fun top =>
    hj (show p∈(f j).ker by rw [top]; trivial))
  have inj := (f j).ker_eq_bot_iff.mp bot
  exact ⟨j,inj,Nat.card_le_card_of_injective _ inj⟩

end BabaiSeressKernelCompression
