import BabaiSeressTupleDiscrepancies
import BabaiSeressAnchoredLift

/-! # One word for all translation coordinates of modulus dividing M -/

namespace BabaiSeressResidueLift

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressConjugacyProfiles
  BabaiSeressTranslationLift BabaiSeressTupleDiscrepancies
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}

theorem read_row {R : Type*} [CommRing R] {l : ℕ} (a : Fin l → Alt X)
    (c : Fin l → R) (z : Alt X) (mat : (∑ i, c i • tupleGraph R 1 (a i))=tupleGraph R 1 z)
    (f : X → R) (x : X) : (∑ i, c i*f ((a i).val x))=f (z.val x) := by
  let row : (((Fin 1 → X) × (Fin 1 → X)) → R) →ₗ[R] R :=
    { toFun := fun b => ∑ y, b (fun _ => x,y)*f (y 0)
      map_add' := by intro b d; simp only [Pi.add_apply,add_mul,sum_add_distrib]
      map_smul' := by intro r b; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply] }
  have read (g : Alt X) : row (tupleGraph R 1 g)=f (g.val x) := by
    change (∑ y : Fin 1 → X, (if g • (fun _ : Fin 1 => x)=y then (1:R) else 0)*f (y 0))=_
    simp [ite_mul]
    rfl
  simpa only [map_sum,map_smul,read,smul_eq_mul] using congrArg row mat

theorem residue_word {M l L : ℕ} [NeZero M] (a : Fin l → Alt X) (c : Fin l → ZMod M)
    (z : Alt X) (cost : ∀ i, Short S L (a i))
    (mat : (∑ i, c i • tupleGraph (ZMod M) 1 (a i))=tupleGraph (ZMod M) 1 z) :
    ∃ w, Short S (l*(M*L)) w ∧ ∀ p : ℕ, [NeZero p] → p∣M →
      ∀ x, agreesAt (p := p) a z x → w.val x=z.val x := by
  classical
  have powers (i : Fin l) (j : ℕ) : Short S (j*L) ((a i)^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa only [pow_succ,Nat.succ_mul] using short_mul ih (cost i)
  have build (I : Finset (Fin l)) : ∃ w, Short S (I.card*(M*L)) w ∧
      ∀ (p : ℕ) (B : Finset X) (f : X → ZMod p) (t : Fin l → ZMod p), actsOn a B f t →
        ∀ x∈B, w.val x∈B ∧ f (w.val x)=f x+∑ i∈I, ((c i).val : ZMod p)*t i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,fun x => by simp,fun _ B f t _ x hx => by simpa using hx⟩
    | @insert i I hi ih =>
      obtain ⟨w,wc,work⟩ := ih
      have sc := short_mono (Nat.mul_le_mul_right L (c i).val_lt.le) (powers i (c i).val)
      refine ⟨(a i)^(c i).val*w,?_,?_⟩
      · simpa only [card_insert_of_notMem hi,Nat.add_mul,one_mul,Nat.add_comm (I.card*(M*L))]
          using short_mul sc wc
      · intro p B f t act x hx
        obtain ⟨inside,old⟩ := work p B f t act x hx
        have advance (j : ℕ) : ((a i)^j).val (w.val x)∈B ∧
            f (((a i)^j).val (w.val x))=f (w.val x)+(j : ZMod p)*t i := by
          induction j with
          | zero => simpa using inside
          | succ j ih =>
            obtain ⟨inB,step⟩ := act i _ ih.1
            rw [pow_succ',Subgroup.coe_mul,mul_apply]
            exact ⟨inB,by rw [step,ih.2,Nat.cast_succ,add_mul,one_mul,add_assoc]⟩
        obtain ⟨inB,eq⟩ := advance (c i).val
        exact ⟨inB,by rw [Subgroup.coe_mul,mul_apply,eq,old,sum_insert hi]; abel⟩
  obtain ⟨w,wc,work⟩ := build univ
  refine ⟨w,by simpa using wc,?_⟩
  intro p inst dvd x test
  let φ := ZMod.castHom dvd (ZMod p)
  have coeff (i : Fin l) : φ (c i)=((c i).val : ZMod p) := calc
    _ = φ (((c i).val : ℕ) : ZMod M) := by rw [ZMod.natCast_zmod_val]
    _ = _ := map_natCast φ _
  have expected (f : X → ZMod p) : (∑ i, ((c i).val : ZMod p)*f ((a i).val x))=f (z.val x) := by
    have eq := congrArg φ (read_row a c z mat (fun y => ((f y).val : ZMod M)) x)
    simpa only [map_sum,map_mul,coeff,map_natCast,ZMod.natCast_zmod_val] using eq
  have mass : (∑ i, ((c i).val : ZMod p))=1 := by simpa using expected (fun _ => 1)
  obtain ⟨B,hx,_,preserve,sep⟩ := test
  have inside := (work p B (fun _ => 0) (fun _ => 0) (fun i y hy => ⟨preserve i y hy,by simp⟩) x hx).1
  by_contra diff
  obtain ⟨f,t,chart,apart⟩ := sep _ inside diff
  apply apart
  have atX (i : Fin l) := (chart i x hx).2
  have eq := expected f
  simp only [atX,mul_add,sum_add_distrib,←sum_mul,mass,one_mul] at eq
  exact (work p B f t chart x hx).2.trans eq

/-- The modulus may grow with the degree. If `M ≤ n^D`, the word length
is at most `n^(3*D+11)` for `n ≥ 7`. Individual points can use different
divisors of `M` without changing the word. -/
theorem anchored_residues (n M : ℕ) [NeZero M] (room : 7≤n) (three : 3∣M)
    (S : Set (Alt (Fin n))) (gen : Subgroup.closure S=⊤) (v : Fin 5 ↪ Fin n) :
    ∃ (l : ℕ) (a : Fin l → Alt (Fin n)) (z w : Alt (Fin n)), l≤M*n^2 ∧
      (∀ i, Short S (7*M*n^8) (a i)) ∧ z.val.support={v 0,v 1,v 2} ∧
      w≠1 ∧ Short S (7*M^3*n^10) w ∧ (∀ x∈z.val.support, w.val x=z.val x) ∧
      (∀ (p : ℕ) [NeZero p], p∣M → ∀ x, agreesAt (p := p) a z x → w.val x=z.val x) ∧
      w.val.support.card≤3+(univ.filter fun x =>
        x∉z.val.support ∧ ¬∃ p : ℕ, 0<p ∧ p∣M ∧ agreesAt (p := p) a z x).card := by
  classical
  obtain ⟨d,u,dc,_,support⟩ := BabaiSeressExactMarker.exact_three_point_error gen v (by simpa using room)
  simp only [Fintype.card_fin] at dc
  let z := errorWord d (d^4) u
  change z.val.support={v 0,v 1,v 2} at support
  let P : Fin 3 → Fin n := ![v 0,v 1,v 2]
  let s (j : Fin 3) := u.val.symm (P j)
  let t (j : Fin 3) := d.val (s j)
  obtain ⟨l,lc,h,c,hc,mat⟩ := ring_combination (ZMod M) M (by simpa using M.lt_two_pow_self.le)
    gen 1 (3+3) (Fin.append s t) d (d^4) u
  norm_num only [Fintype.card_fin,Nat.reduceMul,Nat.reduceAdd] at lc hc
  let a (i : Fin l) := errorWord d (d^4) (h i)
  have pinned (i : Fin l) (j : Fin 3) : (a i).val (P j)=z.val (P j) := by
    have left := (hc i).2 (Fin.castAdd 3 j)
    have right := (hc i).2 (Fin.natAdd 3 j)
    rw [Fin.append_left] at left
    rw [Fin.append_right] at right
    have back : (h i).val.symm (P j)=s j := (h i).val.symm_apply_eq.mpr (by
      simpa only [s,Equiv.apply_symm_apply] using left.symm)
    change (d^4).val.symm ((h i).val (d.val ((h i).val.symm (P j))))=
      (d^4).val.symm (u.val (d.val (s j)))
    rw [back]; exact congrArg (d^4).val.symm right
  have pins (i : Fin l) (x : Fin n) (hx : x∈z.val.support) : (a i).val x=z.val x := by
    rw [support] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact pinned i 0
    · exact pinned i 1
    · exact pinned i 2
  have cost (i : Fin l) : Short S (7*M*n^8) (a i) := by
    have grow : n^6≤M*n^8 := (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 6≤8)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne M)))
    have dp : Short S ((n^6+n^6)+(n^6+n^6)) (d^4) := by
      rw [show 4=2+2 by decide,pow_add,sq]
      exact short_mul (short_mul dc dc) (short_mul dc dc)
    rw [Nat.mul_assoc]
    exact short_mono (by omega) (short_mul (short_inv dp) (short_mul (short_mul (hc i).1 dc) (short_inv (hc i).1)))
  obtain ⟨w,wc,works⟩ := residue_word a c z cost mat
  have size : z.val.support.card=3 := by rw [support]; simp [v.injective.eq_iff]
  have cube : z.val^3=1 := (card_support_eq_three_iff.mp size).orderOf ▸ pow_orderOf_eq_one z.val
  have triple (x : Fin n) (hx : x∈z.val.support) := works 3 three x (BabaiSeressAnchoredLift.on_triple a z x cube hx pins)
  have moved : v 0∈z.val.support := by simp [support]
  have ne : w≠1 := fun eq => mem_support.mp moved ((triple _ moved).symm.trans (eq ▸ rfl))
  have length : Short S (7*M^3*n^10) w := short_mono
    ((Nat.mul_le_mul_right _ lc).trans_eq (by ring)) wc
  refine ⟨l,a,z,w,lc,cost,support,ne,length,triple,works,?_⟩
  rw [←size]
  apply (card_le_card ?_).trans (card_union_le ..)
  intro x hx
  by_cases hz : x∈z.val.support
  · exact mem_union_left _ hz
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hz,?_⟩)
    rintro ⟨p,pos,dvd,ok⟩
    have : NeZero p := ⟨pos.ne'⟩
    exact mem_support.mp hx ((works p dvd x ok).trans (notMem_support.mp hz))

end BabaiSeressResidueLift

#print axioms BabaiSeressResidueLift.residue_word
#print axioms BabaiSeressResidueLift.anchored_residues
