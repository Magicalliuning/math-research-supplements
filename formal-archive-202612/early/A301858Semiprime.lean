import A301858Composite

/-! A direct integral reflection proof for infinitely many squarefree
semiprimes missed by the previous five denominator filters. -/
namespace A301858Semiprime
open A301858Prime A301858Rotations A301858Composite

private def shortLine (A B : ℤ) : Prop := 0 < 2*(A^2+B^2) ∧ 2*(A^2+B^2) ≤ 722
private instance (A B : ℤ) : Decidable (shortLine A B) := by unfold shortLine; infer_instance

private def allowed (q : ℕ) (f : Frame) : Prop :=
  f.e≠0 ∧ f.w≠0 ∧ f.e*(f.u^2+f.v^2+f.w^2)=2*(q:ℤ) ∧
  shortLine ((q:ℤ)-f.e*f.u^2) (-f.e*f.u*f.v) ∧
  shortLine (-f.e*f.u*f.v) ((q:ℤ)-f.e*f.v^2) ∧ shortLine f.u f.v

private instance (q : ℕ) (f : Frame) : Decidable (allowed q f) := by unfold allowed; infer_instance


private theorem reflect_large {q n : ℕ} (sf : Squarefree n) (hb : 722 < n) {a b : ℤ}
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



private def frames : List Frame :=
  [⟨1,-6,1,1⟩,⟨1,-3,3,2⟩,⟨1,-1,6,1⟩,⟨1,1,6,1⟩,⟨1,3,3,2⟩,⟨1,6,1,1⟩,⟨2,-5,3,1⟩,⟨2,-3,5,1⟩,⟨2,3,5,1⟩,⟨2,5,3,1⟩]

private def onLine (x y : ZMod 19) (f : Frame) : Bool :=
  decide ((f.u:ZMod 19)*x+(f.v:ZMod 19)*y=0)

private theorem valid : ∀ f∈frames, allowed 19 f := by decide +kernel

set_option maxRecDepth 12000 in
private theorem cover : ∀ x y : ZMod 19, x^2+y^2=18 → frames.any (onLine x y)=true := by
  decide +kernel

theorem reflection19 {n : ℕ} (sf : Squarefree n) (big : 722<n) (hm : n%19=9)
    (rep : ∃ u v : ℕ, n=u^2+v^2) : PositiveThree (2*(n:ℤ)) := by
  obtain ⟨u,v,hu⟩ := rep
  let a := (u:ℤ)+v
  let b := (u:ℤ)-v
  have he : a^2+b^2=2*(n:ℤ) := by dsimp [a,b]; rw [hu]; push_cast; ring
  have eqp : (n:ZMod 19)=9 := (ZMod.natCast_eq_natCast_iff n 9 19).mpr (by simpa [Nat.ModEq] using hm)
  have hz := congrArg (fun z : ℤ => (z:ZMod 19)) he
  push_cast at hz
  rw [eqp] at hz
  have eq : (a:ZMod 19)^2+(b:ZMod 19)^2=18 := by convert hz using 1; norm_num
  obtain ⟨f,hf,hl⟩ := List.any_eq_true.mp (cover _ _ eq)
  have zero : (f.u:ZMod 19)*(a:ZMod 19)+(f.v:ZMod 19)*(b:ZMod 19)=0 := of_decide_eq_true hl
  exact reflect_large sf big he f (valid _ hf)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using zero))

/-- An unbounded family of squarefree genuine H2 inputs. Each misses all
five earlier congruence tests and has a three-nonzero-square witness. -/
theorem unbounded (B : ℕ) : ∃ p>B, p.Prime ∧ p≠5 ∧ Squarefree (5*p) ∧ 65<5*p ∧
    (5*p)%12=5 ∧ (∀ q∈(5*p).primeFactors, q%4=1) ∧
    (∀ q∈denominators, (5*p)%q∉goodResidues q) ∧ PositiveThree (2*((5*p:ℕ):ℤ)) := by
  obtain ⟨p,large,pp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 722)
    (by decide : 3879876≠0) (by decide : Nat.Coprime 2655001 3879876)
  change p%3879876=2655001%3879876 at hm
  norm_num at hm
  have h5 : Nat.Prime 5 := by decide
  have ne : 5≠p := by omega
  have cop := (Nat.coprime_primes h5 pp).mpr ne
  have sf := (Nat.squarefree_mul cop).mpr ⟨h5.squarefree,pp.squarefree⟩
  have split (q : ℕ) (hq : q∈(5*p).primeFactors) : q%4=1 := by
    have qp := Nat.prime_of_mem_primeFactors hq
    rcases qp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq qp h5).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq qp pp).mp h]; omega
  have rep := (Nat.eq_sq_add_sq_iff (n:=5*p)).mpr (by
    intro q hq h3
    have := split q hq
    omega)
  refine ⟨p,by omega,pp,ne.symm,sf,by omega,by omega,split,?_,reflection19 sf (by omega) (by omega) rep⟩
  intro q hq
  simp [denominators] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp [goodResidues,residues] <;> omega

end A301858Semiprime
#print axioms A301858Semiprime.reflection19
#print axioms A301858Semiprime.unbounded

