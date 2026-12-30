import A301858Squarefree
import A301858Rotations

/-! Fixed-denominator reflection filters work for squarefree composite
inputs as well. Finite coordinate bounds replace primality. -/
namespace A301858Composite
open A301858Prime A301858Rotations A301858Squarefree

private def families (q : ℕ) : List Frame :=
  if q=5 then [⟨1,0,2,2⟩,⟨0,1,2,2⟩]
  else if q=7 then [⟨1,3,2,1⟩,⟨1,-3,2,1⟩,⟨3,1,2,1⟩,⟨3,-1,2,1⟩] else pool q

def goodResidues (q : ℕ) : List ℕ :=
  if q=5 then [2,3] else if q=7 then [3,5,6] else residues q

def denominators : List ℕ := [5,7,11,13,17]

private def shortLine (A B : ℤ) : Prop := 0 < 2*(A^2+B^2) ∧ 2*(A^2+B^2) ≤ 578
private instance (A B : ℤ) : Decidable (shortLine A B) := by unfold shortLine; infer_instance

private def allowed (q : ℕ) (f : Frame) : Prop :=
  f.e≠0 ∧ f.w≠0 ∧ f.e*(f.u^2+f.v^2+f.w^2)=2*(q:ℤ) ∧
  shortLine ((q:ℤ)-f.e*f.u^2) (-f.e*f.u*f.v) ∧
  shortLine (-f.e*f.u*f.v) ((q:ℤ)-f.e*f.v^2) ∧ shortLine f.u f.v

private instance (q : ℕ) (f : Frame) : Decidable (allowed q f) := by unfold allowed; infer_instance

/-- A vanishing integral line imposes a divisibility condition on any
squarefree norm, even when that norm has several prime factors. -/
theorem line_divisibility {n : ℕ} (sf : Squarefree n) {a b A B : ℤ}
    (he : a^2+b^2=2*(n:ℤ)) (zero : A*a+B*b=0) : (n:ℤ) ∣ 2*(A^2+B^2) := by
  have lag : (A*b-B*a)^2=2*(n:ℤ)*(A^2+B^2) := by
    calc
      _ = (A^2+B^2)*(a^2+b^2)-(A*a+B*b)^2 := by ring
      _ = _ := by rw [zero,he]; ring
  have d : (n:ℤ) ∣ (A*b-B*a)^2 := ⟨2*(A^2+B^2),by rw [lag]; ring⟩
  have absD : n ∣ (A*b-B*a).natAbs^2 := by simpa using Int.natAbs_dvd_natAbs.mpr d
  have linearD : (n:ℤ) ∣ A*b-B*a := Int.natAbs_dvd_natAbs.mp
    (by simpa using (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp absD)
  obtain ⟨k,hk⟩ := linearD
  have nz : (n:ℤ) ≠ 0 := by exact_mod_cast sf.ne_zero
  refine ⟨k^2,?_⟩
  apply mul_left_cancel₀ nz
  rw [hk] at lag
  linear_combination -lag

private theorem reflect_large {q n : ℕ} (sf : Squarefree n) (hb : 578 < n) {a b : ℤ}
    (he : a^2+b^2=2*(n:ℤ)) (f : Frame) (hf : allowed q f)
    (hd : (q:ℤ) ∣ f.u*a+f.v*b) : PositiveThree (2*(n:ℤ)) := by
  obtain ⟨E,W,hn,hx,hy,hz⟩ := hf
  obtain ⟨k,hk⟩ := hd
  have line {A B : ℤ} (h : shortLine A B) : A*a+B*b≠0 := by
    intro eq
    have le := Int.le_of_dvd h.1 (line_divisibility sf he eq)
    obtain ⟨_,cap⟩ := h
    omega
  refine ⟨a-f.e*k*f.u,b-f.e*k*f.v,-f.e*k*f.w,?_,?_,?_,?_⟩
  · intro h
    apply line hx
    linear_combination (q:ℤ)*h-f.e*f.u*hk
  · intro h
    apply line hy
    linear_combination (q:ℤ)*h-f.e*f.v*hk
  · intro h
    have zk : k=0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right W)).resolve_left (neg_ne_zero.mpr E)
    apply line hz
    simpa [zk] using hk
  · linear_combination -he+2*f.e*k*hk-f.e*k^2*hn

private def normFits (q : ℕ) (x y : ZMod q) : Bool :=
  (goodResidues q).any fun r => decide (x^2+y^2=2*(r:ZMod q))

private def onLine (q : ℕ) (x y : ZMod q) (f : Frame) : Bool :=
  decide ((f.u:ZMod q)*x+(f.v:ZMod q)*y=0)

private theorem validPool {q : ℕ} (hq : q ∈ denominators) : ∀ f ∈ families q, allowed q f := by
  simp [denominators] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem coverPool {q : ℕ} (hq : q ∈ denominators) :
    ∀ x y : ZMod q, normFits q x y = true → (families q).any (onLine q x y) = true := by
  simp [denominators] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private def smallTriples : List (ℕ × ℕ × ℕ) := [
  (1,3,12), (3,5,12), (3,7,12), (1,9,12), (3,4,15), (3,3,16), (3,8,15),
  (3,12,13), (3,9,16), (1,12,15), (5,12,15), (3,3,20), (3,12,17), (3,4,21),
  (3,9,20), (3,8,21), (4,9,21), (9,9,20), (1,3,24), (3,5,24), (3,7,24),
  (1,9,24), (3,12,23), (3,11,24), (8,15,21), (3,4,27), (3,12,25), (1,15,24),
  (4,9,27), (3,20,21), (1,12,27), (4,21,21), (7,12,27), (3,19,24), (4,15,27),
  (3,12,29), (1,21,24), (3,3,32), (7,21,24), (9,15,28), (3,4,33), (3,20,27)]

private def cert (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.1≠0 ∧ t.2.1≠0 ∧ t.2.2≠0 ∧ 2*n=t.1^2+t.2.1^2+t.2.2^2)

set_option maxRecDepth 12000 in
theorem small {n : ℕ} (lo : 65 < n) (hi : n ≤ 578) (hm : n%12=5) :
    PositiveThree (2*(n:ℤ)) := by
  have table : ∀ k : Fin 579, 65 < k.val → k.val%12=5 → smallTriples.any (cert k.val)=true := by
    decide +kernel
  obtain ⟨t,_,h⟩ := List.any_eq_true.mp (table ⟨n,by omega⟩ lo hm)
  have hc : t.1≠0 ∧ t.2.1≠0 ∧ t.2.2≠0 ∧ 2*n=t.1^2+t.2.1^2+t.2.2^2 := of_decide_eq_true h
  exact ⟨t.1,t.2.1,t.2.2,by exact_mod_cast hc.1,by exact_mod_cast hc.2.1,
    by exact_mod_cast hc.2.2.1,by exact_mod_cast hc.2.2.2⟩

/-- This five-denominator sieve is unconditional for every input of either
upstream step. Neither the sieve nor the proof assumes that n is prime. -/
theorem represented_classes {q n : ℕ} (hq : q ∈ denominators)
    (lo : 65 < n) (hm : n%12=5) (good : n%q ∈ goodResidues q)
    (rep : ∃ u v : ℤ, (n:ℤ)=u^2+v^2) : PositiveThree (2*(n:ℤ)) := by
  by_cases hi : n ≤ 578
  · exact small lo hi hm
  by_cases sf : Squarefree n
  · obtain ⟨u,v,hu⟩ := rep
    let a := u+v
    let b := u-v
    have he : a^2+b^2=2*(n:ℤ) := by dsimp [a,b]; rw [hu]; ring
    have hz := congrArg (fun z : ℤ => (z:ZMod q)) he
    push_cast at hz
    have eqp : (n:ZMod q)=((n%q:ℕ):ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq])
    have fits : normFits q a b = true :=
      List.any_eq_true.mpr ⟨n%q,good,decide_eq_true (hz.trans (congrArg (2*·) eqp))⟩
    obtain ⟨f,hf,hline⟩ := List.any_eq_true.mp (coverPool hq _ _ fits)
    have hmod : (f.u:ZMod q)*(a:ZMod q)+(f.v:ZMod q)*(b:ZMod q)=0 := of_decide_eq_true hline
    apply reflect_large sf (by omega) he f (validPool hq _ hf)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hmod)
  · exact nonsquarefree (Nat.odd_iff.mpr (by omega)) sf rep

def RemainingH2 : Prop :=
  ∀ n : ℕ, ¬n.Prime → 578 < n → n%12=5 → Squarefree n →
    (∀ p ∈ n.primeFactors, p%4=1) → (∀ q ∈ denominators, n%q ∉ goodResidues q) →
    PositiveThree (2*(n:ℤ))

theorem H2_iff_remaining : OMA.R_oeis_a301858_R1.H2 ↔ RemainingH2 := by
  rw [H2_iff_squarefree_split]
  constructor
  · intro h n np lo hm sf split _
    exact h n np (by omega) hm sf split
  · intro h n np lo hm sf split
    by_cases hi : n ≤ 578
    · exact small lo hi hm
    by_cases miss : ∀ q ∈ denominators, n%q ∉ goodResidues q
    · exact h n np (by omega) hm sf split miss
    push Not at miss
    obtain ⟨q,hq,hr⟩ := miss
    obtain ⟨u,v,hu⟩ := (Nat.eq_sq_add_sq_iff (n:=n)).mpr (by
      intro p hp h3
      have := split p hp
      omega)
    exact represented_classes hq lo hm hr ⟨u,v,by exact_mod_cast hu⟩

end A301858Composite

#print axioms A301858Composite.line_divisibility
#print axioms A301858Composite.small
#print axioms A301858Composite.represented_classes
#print axioms A301858Composite.H2_iff_remaining

