import Stable
/-!
# An affine iteration criterion for A303462

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

def InImage (x : ℕ) := ∃ k : ℕ, a (k+1) = x
def appendBlock (b x : ℕ) := 10^(word b).length*x+b

theorem append_digits (b x : ℕ) :
    word (appendBlock b x) = word x ++ word b := by
  by_cases h : x = 0
  · simp [h,word,appendBlock]
  let l := Nat.digits 10 b ++ Nat.digits 10 x
  have val : Nat.ofDigits 10 l = appendBlock b x := by
    simp [l,Nat.ofDigits_append,Nat.ofDigits_digits,appendBlock,word,add_comm]
  have repr : Nat.digits 10 (Nat.ofDigits 10 l) = l := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      rcases List.mem_append.mp hd with u|u <;> exact Nat.digits_lt_base (by decide) u
    · intro hn
      have hx := (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr h
      unfold l
      rw [List.getLast_append_of_right_ne_nil _ _ hx]
      exact Nat.getLast_digit_ne_zero 10 h
  rw [←val, word,repr]
  simp [l,word]

theorem iterate_digits {b r : ℕ} {v : ℕ → ℕ} (block : word b = seg v r)
    (per : Function.Periodic v r) (x n : ℕ) :
    word ((appendBlock b)^[n] x) = word x ++ seg v (r*n) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    have p : Function.Periodic v (r*n) := by
      simpa only [smul_eq_mul,mul_comm] using per.nsmul n
    have eq : seg v (r*(n+1)) = seg v (r*n) ++ seg v r := by
      unfold seg
      rw [Nat.mul_succ,List.range_add,List.map_append,List.map_map]
      have h : v ∘ (fun y => r*n+y) = v := by
        funext i
        change v (r*n+i) = v i
        rw [Nat.add_comm,p i]
      rw [h]
    rw [Function.iterate_succ_apply',append_digits,ih,block,eq,List.append_assoc]

theorem withLeft_iff {u : ℕ} {v : ℕ → ℕ} {r : ℕ} :
    WithLeft u v r ↔ ∃ k, W k = word u ++ seg v r := by
  constructor
  · rintro ⟨k,l,h,e⟩
    refine ⟨k,List.ext_getElem (by rw [l,List.length_append,seglen]) ?_⟩
    intro j hj hj'
    rw [←List.getD_eq_getElem _ 0 hj,←List.getD_eq_getElem _ 0 hj']
    by_cases lt : j < (word u).length
    · rw [List.getD_append _ _ _ _ lt]
      exact h _ lt
    · rw [List.getD_append_right _ _ _ _ (by omega),atSeg _ (by omega)]
      have z := e (j-(word u).length) (by omega)
      rw [Nat.add_sub_of_le (by omega : (word u).length ≤ j)] at z
      exact z
  · rintro ⟨k,eq⟩
    refine ⟨k,by rw [eq,List.length_append,seglen],?_,?_⟩
    · intro j hj
      rw [atW,eq,List.getD_append _ _ _ _ hj]
    · intro j hj
      rw [atW,eq,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,atSeg _ hj]

theorem iterate_iff {b r : ℕ} {v : ℕ → ℕ} (block : word b = seg v r)
    (per : Function.Periodic v r) (x n : ℕ) :
    InImage ((appendBlock b)^[n] x) ↔ WithLeft x v (r*n) := by
  rw [withLeft_iff,←iterate_digits block per]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,by rw [W,e]⟩
  · rintro ⟨k,e⟩
    refine ⟨k,?_⟩
    have q := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) e
    simpa only [W,word,List.reverse_reverse,Nat.ofDigits_digits] using q

/-- A term containing a further appended positive block comes strictly
after the shorter, nonempty prefix. -/
theorem append_earlier {b x k : ℕ} (hb : 0 < b) (hx : 0 < x)
    (hitx : a (k+1) = appendBlock b x) : ∃ i < k, a (i+1) = x := by
  have e : W k = word x ++ word b := by rw [W,hitx,append_digits]
  have lt : (word x).length < (W k).length := by
    rw [e,List.length_append]
    exact Nat.lt_add_of_pos_right (headsize hb)
  have fit : Fits (stream k) x := by
    apply compatible lt
    · intro j hj _
      rw [e,List.getD_append _ _ _ _ hj]
    · intro _
      rw [e,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      exact lead hb
  obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp (earlier hx fit (shorter lt))
  have ik := hi
  rw [terms_length] at ik
  have q := terms_getD_eq_a (N:=k) (n:=i+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,h] at q
  exact ⟨i,ik,q.symm⟩

theorem ordered {b u : ℕ} (hb : 0 < b) (hu : 0 < u)
    (h : ∀ n : ℕ, 0 < n → InImage ((appendBlock b)^[n] u)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, a (k n+1) = (appendBlock b)^[n] u := by
  have pos (n) : 0 < (appendBlock b)^[n] u := by
    cases n with
    | zero => exact hu
    | succ n => rw [Function.iterate_succ_apply',appendBlock];omega
  have all (n : ℕ) : ∃ i, a (i+1) = (appendBlock b)^[n] u := by
    obtain ⟨j,e⟩ := h (n+1) (by omega)
    rw [Function.iterate_succ_apply'] at e
    obtain ⟨i,_,z⟩ := append_earlier hb (pos n) e
    exact ⟨i,z⟩
  choose k hk using all
  refine ⟨k,strictMono_nat_of_lt_succ ?_,hk⟩
  intro n
  have e := hk (n+1)
  rw [Function.iterate_succ_apply'] at e
  obtain ⟨i,hlt,z⟩ := append_earlier hb (pos n) e
  have inj : Function.Injective (fun j : ℕ => a (j+1)) := by
    intro j l eq
    let N := j+l+1
    have hj : j < (terms N).length := by rw [terms_length];unfold N;omega
    have hl : l < (terms N).length := by rw [terms_length];unfold N;omega
    have aj := terms_getD_eq_a (N:=N) (n:=j+1) (by omega) (by unfold N;omega)
    have al := terms_getD_eq_a (N:=N) (n:=l+1) (by omega) (by unfold N;omega)
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj] at aj
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hl] at al
    exact (good N).1.1.getElem_inj_iff.mp (aj.trans (eq.trans al.symm))
  rwa [inj ((hk n).trans z.symm)]
end
end Suffix303
#print axioms Suffix303.ordered

namespace Suffix303
/-- One missing m would force a *fixed* positive starter u and arbitrarily
long blocks b with prefix m1 generating ordered affine orbits in the image.
No smaller starter works even for a single positive iterate. -/
theorem affine_obstruction {m : ℕ} (hm : 0 < m)
    (miss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ u : ℕ, 0 < u ∧ u < 10^(20*((word m).length+1)^2) ∧
    ∀ L : ℕ, ∃ b : ℕ, u < b ∧ L < (word b).length ∧
      (word m).length < (word b).length ∧
      (∀ j < (word m).length, (word b).getD j 0 = (word m).getD j 0) ∧
      (word b).getD (word m).length 0 = 1 ∧
      (∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, a (k n+1) = (appendBlock b)^[n] u) ∧
      ∀ n : ℕ, 0 < n → ∀ y < u, ¬ InImage ((appendBlock b)^[n] y) := by
  obtain ⟨r,v,u,hr,per,hd,front,guard,hu,bd,powers,_⟩ :=
    constant_obstruction hm miss _ le_rfl
  refine ⟨u,hu,bd,?_⟩
  intro L
  let z := L+(word u).length+r+1
  let R := r*z
  have le : z ≤ R := Nat.le_mul_of_pos_left _ (by omega : 0 < r)
  have ok : Supports 0 v := by
    refine ⟨hd,fun _ => ?_⟩
    rw [front _ (headsize hm)]
    exact lead hm
  obtain ⟨b,hb,lb,e⟩ := large_word v ok (R-1)
  have rp : 1 ≤ R := by unfold z at le;omega
  rw [Nat.sub_add_cancel rp] at lb e
  have long : (word m).length < R := by unfold z at le;omega
  have blk : word b = seg v R := by
    apply List.ext_getElem (by rw [seglen];exact lb)
    intro j hj hj'
    rw [←List.getD_eq_getElem _ 0 hj,←List.getD_eq_getElem _ 0 hj',atSeg _ (by omega)]
    exact e _ (by omega)
  have periodic : Function.Periodic v R := by
    simpa only [R,smul_eq_mul,mul_comm] using per.nsmul z
  have min (n : ℕ) (hn : 0 < n) : IsLeast {x | InImage ((appendBlock b)^[n] x)} u := by
    have h : {x | InImage ((appendBlock b)^[n] x)} = {x | WithLeft x v (r*(z*n))} := by
      ext x
      simp only [Set.mem_ofPred_eq,iterate_iff blk periodic,R,mul_assoc]
    rw [h]
    exact powers _ (Nat.mul_pos (by unfold z;omega : 0 < z) hn)
  refine ⟨b,shorter (by unfold z at le;omega),by unfold z at le;omega,by omega,
    fun j hj => (e j (by omega)).trans (front j hj),(e _ long).trans guard,
    ordered hb hu (fun n hn => (min n hn).1),?_⟩
  intro n hn y hy he
  exact hy.not_ge ((min n hn).2 he)

/-- Only ordered infinite affine orbits with a small positive starter
need be tested. One smaller starter at *one* positive iterate suffices. -/
theorem affine_iff : OMA.R_oeis_a303462_R1.H2 ↔
    ∀ u b : ℕ, 0 < u → u < b →
      (∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, a (k n+1) = (appendBlock b)^[n] u) →
      ∃ n : ℕ, 0 < n ∧ ∃ y < u, InImage ((appendBlock b)^[n] y) := by
  constructor
  · intro full u b hu hb _
    obtain ⟨_|i,hi,e⟩ := full b (by omega)
    · omega
    refine ⟨1,by decide,0,hu,i,?_⟩
    simp [appendBlock,e]
  · intro down
    by_contra! fail
    unfold OMA.R_oeis_a303462_R1.H2 at fail
    push Not at fail
    obtain ⟨m,hm,miss⟩ := fail
    obtain ⟨u,hu,_,branch⟩ := affine_obstruction hm miss
    obtain ⟨b,hb,_,_,_,_,chain,no⟩ := branch 0
    obtain ⟨n,hn,y,hy,h⟩ := down u b hu hb chain
    exact no n hn y hy h
end Suffix303
#print axioms Suffix303.affine_obstruction
#print axioms Suffix303.affine_iff
