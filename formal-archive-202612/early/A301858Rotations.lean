import A301858Prime
import Mathlib.Data.Nat.ChineseRemainder

/-! Integral reflections of binary representations of 2p. The last lemma
also explains the obstruction shared by any fixed rational orthogonal matrix. -/
namespace A301858Rotations
open A301858Prime

structure Frame where
  u : ℤ
  v : ℤ
  w : ℤ
  e : ℤ
  deriving DecidableEq, Repr

def safeLine (A B : ℤ) : Prop :=
  let n := (2*(A^2+B^2)).natAbs
  n ≠ 0 ∧ ∀ r ∈ n.primeFactors, r≤65

instance (A B : ℤ) : Decidable (safeLine A B) := by unfold safeLine; infer_instance

def Valid (q : ℕ) (f : Frame) : Prop :=
  f.e≠0 ∧ f.w≠0 ∧ f.e*(f.u^2+f.v^2+f.w^2)=2*(q:ℤ) ∧
  safeLine ((q:ℤ)-f.e*f.u^2) (-f.e*f.u*f.v) ∧
  safeLine (-f.e*f.u*f.v) ((q:ℤ)-f.e*f.v^2) ∧ safeLine f.u f.v

instance (q : ℕ) (f : Frame) : Decidable (Valid q f) := by unfold Valid; infer_instance

private theorem linear_nonzero {p : ℕ} (hp : p.Prime) (hb : 65<p) {a b : ℤ}
    (he : a^2+b^2=2*(p:ℤ)) {A B : ℤ} (hs : safeLine A B) : A*a+B*b ≠ 0 := by
  intro hzero
  have lag : (A*b-B*a)^2=2*(p:ℤ)*(A^2+B^2) := by
    calc
      _ = (A^2+B^2)*(a^2+b^2)-(A*a+B*b)^2 := by ring
      _ = _ := by rw [hzero,he]; ring
  have d : (p:ℤ) ∣ (A*b-B*a)^2 := ⟨2*(A^2+B^2),by rw [lag]; ring⟩
  obtain ⟨k,hk⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow d
  have hpne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have dC : (p:ℤ) ∣ 2*(A^2+B^2) := by
    refine ⟨k^2,?_⟩
    apply mul_left_cancel₀ hpne
    rw [hk] at lag
    linear_combination -lag
  have dn : p ∣ (2*(A^2+B^2)).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dC
  exact (not_le_of_gt hb) (hs.2 _ (Nat.mem_primeFactors.mpr ⟨hp,dn,hs.1⟩))

/-- Apply a reflection whose projection is integral on the input line.
The prime-divisor tests rule out a zero in each output coordinate. -/
theorem reflect {q p : ℕ} (hp : p.Prime) (hb : 65<p) {a b : ℤ}
    (he : a^2+b^2=2*(p:ℤ)) (f : Frame) (hf : Valid q f)
    (hd : (q:ℤ) ∣ f.u*a+f.v*b) : PositiveThree (2*(p:ℤ)) := by
  obtain ⟨E,W,hn,hx,hy,hz⟩ := hf
  obtain ⟨k,hk⟩ := hd
  refine ⟨a-f.e*k*f.u,b-f.e*k*f.v,-f.e*k*f.w,?_,?_,?_,?_⟩
  · intro h
    apply linear_nonzero hp hb he hx
    linear_combination (q:ℤ)*h-f.e*f.u*hk
  · intro h
    apply linear_nonzero hp hb he hy
    linear_combination (q:ℤ)*h-f.e*f.v*hk
  · intro h
    have hk0 : k=0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right W)).resolve_left (neg_ne_zero.mpr E)
    apply linear_nonzero hp hb he hz
    simpa [hk0] using hk
  · linear_combination -he+2*f.e*k*hk-f.e*k^2*hn

def pool : ℕ → List Frame
  | 11 => [⟨1,-1,3,2⟩,⟨3,-1,1,2⟩,⟨1,-3,1,2⟩,⟨1,3,1,2⟩,⟨3,1,1,2⟩,⟨1,1,3,2⟩]
  | 13 => [⟨0,3,2,2⟩,⟨4,3,1,1⟩,⟨4,-1,3,1⟩,⟨4,1,3,1⟩,⟨4,-3,1,1⟩,⟨3,0,2,2⟩]
  | 17 => [⟨0,4,1,2⟩,⟨2,-2,3,2⟩,⟨2,3,2,2⟩,⟨3,2,2,2⟩,⟨3,-2,2,2⟩,⟨2,-3,2,2⟩,
      ⟨2,2,3,2⟩,⟨4,0,1,2⟩]
  | _ => []

def residues : ℕ → List ℕ
  | 11 => [1,3,4,5,9]
  | 13 => [2,5,6,7,8,11]
  | 17 => [1,2,4,8,9,13,15,16]
  | _ => []

private def normFits (q : ℕ) (x y : ZMod q) : Bool :=
  (residues q).any fun r => decide (x^2+y^2=2*(r:ZMod q))

private def onLine (q : ℕ) (x y : ZMod q) (f : Frame) : Bool :=
  decide ((f.u:ZMod q)*x+(f.v:ZMod q)*y=0)

set_option maxRecDepth 12000 in
private theorem validPool {q : ℕ} (hq : q=11 ∨ q=13 ∨ q=17) :
    ∀ f ∈ pool q, Valid q f := by
  rcases hq with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem coverPool {q : ℕ} (hq : q=11 ∨ q=13 ∨ q=17) :
    ∀ x y : ZMod q, normFits q x y = true → (pool q).any (onLine q x y) = true := by
  rcases hq with rfl|rfl|rfl <;> decide +kernel

/-- The three explicit reflection families cover the specified p-residues
for every prime input of the upstream step, including the small ones above 65. -/
theorem reflected_classes {q p : ℕ} (hq : q=11 ∨ q=13 ∨ q=17)
    (hp : p.Prime) (hb : 65<p) (hm : p%12=5) (hr : p%q ∈ residues q) :
    PositiveThree (2*(p:ℤ)) := by
  have : NeZero q := ⟨by omega⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hu⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  let a : ℤ := (u:ℤ)+v
  let b : ℤ := (u:ℤ)-v
  have hcast : (u:ℤ)^2+(v:ℤ)^2=(p:ℤ) := by exact_mod_cast hu
  have he : a^2+b^2=2*(p:ℤ) := by dsimp [a,b]; linear_combination 2*hcast
  have hz := congrArg (fun z : ℤ => (z:ZMod q)) he
  push_cast at hz
  have eqp : (p:ZMod q)=((p%q:ℕ):ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq])
  have fits : normFits q a b = true := by
    exact List.any_eq_true.mpr ⟨p%q,hr,decide_eq_true (hz.trans (congrArg (2*·) eqp))⟩
  obtain ⟨f,hf,hline⟩ := List.any_eq_true.mp (coverPool hq _ _ fits)
  have hmod : (f.u:ZMod q)*(a:ZMod q)+(f.v:ZMod q)*(b:ZMod q)=0 := of_decide_eq_true hline
  apply reflect hp hb he f (validPool hq _ hf)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hmod)

/-- Over a field, a nonzero isotropic row perpendicular to (a,b,0)
forces the negative binary norm to be a square. -/
theorem square_obstruction {F : Type*} [Field F] {a b u v w : F}
    (hn : a^2+b^2≠0) (hi : u^2+v^2+w^2=0)
    (hrow : u≠0 ∨ v≠0 ∨ w≠0) (hd : a*u+b*v=0) :
    ∃ r : F, r^2= -(a^2+b^2) := by
  have lag : (a*v-b*u)^2+(a*u+b*v)^2=(a^2+b^2)*(u^2+v^2) := by ring
  have sq : (a*v-b*u)^2= -(a^2+b^2)*w^2 := by
    linear_combination lag+(a^2+b^2)*hi-(a*u+b*v)*hd
  have hw : w ≠ 0 := by
    intro hw
    have det : a*v-b*u=0 := by simpa [hw] using sq
    have hu : (a^2+b^2)*u=0 := by linear_combination a*hd-b*det
    have hv : (a^2+b^2)*v=0 := by linear_combination b*hd+a*det
    exact hrow.elim (fun h => h ((mul_eq_zero.mp hu).resolve_left hn))
      (fun h => h.elim (fun h => h ((mul_eq_zero.mp hv).resolve_left hn)) (fun h => h hw))
  exact ⟨(a*v-b*u)/w,by rw [div_pow,div_eq_iff (pow_ne_zero _ hw)]; exact sq⟩


private def liftEleven : ℕ → ℕ
  | 29 => 3389
  | 149 => 1409
  | 221 => 221
  | 281 => 1541
  | 389 => 2069
  | 401 => 4181
  | _ => 0

/-- Every one of the six previously uncovered classes contains arbitrarily
large primes reached by the new reflections. -/
theorem new_primes_in_each_class (B r : ℕ) (hr : r ∈ ([29,149,221,281,389,401] : List ℕ)) :
    ∃ p > max B 65, p.Prime ∧ p%420=r ∧ p%11=1 ∧ PositiveThree (2*(p:ℤ)) := by
  have hc : (liftEleven r).Coprime 4620 ∧ liftEleven r%420=r ∧
      liftEleven r%11=1 ∧ liftEleven r%12=5 := by
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨p,lo,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 65)
    (by decide : 4620≠0) hc.1
  rcases hc with ⟨_,h420,h11,h12⟩
  change p%4620=liftEleven r%4620 at hm
  have h11' : p%11=1 := by omega
  exact ⟨p,lo,hp,by omega,h11',reflected_classes (q:=11) (Or.inl rfl) hp (by omega)
    (by omega) (by rw [h11']; decide)⟩

/-- Specialize the field obstruction to a common integer numerator matrix
for a rational orthogonal map. Its rows have squared norm D². -/
theorem matrix_denominator_obstruction {q : ℕ} [Fact q.Prime] {D a b : ℤ}
    (M : Matrix (Fin 3) (Fin 3) ℤ) (hq : (q:ℤ) ∣ D)
    (rows : ∀ i, M i 0^2+M i 1^2+M i 2^2=D^2)
    (primitive : ∃ i j, ¬(q:ℤ) ∣ M i j)
    (integral : ∀ i, D ∣ M i 0*a+M i 1*b)
    (hn : (a:ZMod q)^2+(b:ZMod q)^2 ≠ 0) :
    ∃ r : ZMod q, r^2 = -((a:ZMod q)^2+(b:ZMod q)^2) := by
  obtain ⟨i,j,hj⟩ := primitive
  have hentry : (M i j:ZMod q) ≠ 0 :=
    fun e => hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  have hrow : (M i 0:ZMod q)≠0 ∨ (M i 1:ZMod q)≠0 ∨ (M i 2:ZMod q)≠0 := by
    fin_cases j <;> tauto
  have hc := congrArg (fun n : ℤ => (n:ZMod q)) (rows i)
  push_cast at hc
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq
  have hl := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hq (integral i))
  push_cast at hl
  exact square_obstruction hn (by simpa [hd] using hc) hrow (by simpa [mul_comm] using hl)


private theorem bad_residue {q : ℕ} (hq : q.Prime) (h3 : 3<q) :
    ∃ r : ℕ, r.Coprime q ∧ ¬ IsSquare (-(2*(r:ZMod q))) := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2:ZMod q)≠0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod q) (by rw [ZMod.ringChar_zmod_n]; omega)
  let y : ZMod q := -z/2
  have e : -(2*y)=z := by dsimp [y]; field_simp
  have hy : y ≠ 0 := by
    intro h
    have : z=0 := by simpa [h] using e.symm
    exact hz (this ▸ IsSquare.zero)
  refine ⟨y.val,?_,?_⟩
  · apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hy
  · rwa [ZMod.natCast_zmod_val,e]

/-- For any finite set of denominator primes above three, arbitrarily large
primes in the upstream progression fail the necessary local test at every
one of those denominators simultaneously. At three it fails automatically. -/
theorem finite_denominators_miss (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime) (large : ∀ q ∈ S, 3<q) (B : ℕ) :
    ∃ p > max B 65, p.Prime ∧ p%12=5 ∧
      (∀ q ∈ S, ¬ IsSquare (-(2*(p:ZMod q)))) ∧ ¬ IsSquare (-(2*(p:ZMod 3))) := by
  classical
  let T := insert 12 S
  have h12 : 12 ∉ S := fun h => (by decide : ¬ Nat.Prime 12) (prime _ h)
  let r (q : ℕ) := if h : q ∈ S then (bad_residue (prime _ h) (large _ h)).choose else 5
  have res (q : ℕ) (h : q ∈ S) :
      (r q).Coprime q ∧ ¬ IsSquare (-(2*((r q:ℕ):ZMod q))) := by
    simpa [r,h] using (bad_residue (prime _ h) (large _ h)).choose_spec
  have nz : ∀ q ∈ T, q ≠ 0 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · decide
    · exact (prime _ h).ne_zero
  have co12 (q : ℕ) (h : q ∈ S) : q.Coprime 12 := by
    have pq := prime q h
    have hq := large q h
    have no {n : ℕ} (hn : 0<n) (hlt : n<q) : ¬ q ∣ n :=
      fun d => (not_le_of_gt hlt) (Nat.le_of_dvd hn d)
    apply pq.coprime_iff_not_dvd.mpr
    change ¬ q ∣ 2*2*3
    simp only [pq.dvd_mul]
    have := no (n:=2) (by decide) (by omega)
    have := no (n:=3) (by decide) (by omega)
    tauto
  have pair : Set.Pairwise (T: Set ℕ) Nat.Coprime := by
    intro i hi j hj ne
    rcases Finset.mem_insert.mp hi with rfl|hi <;> rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (ne rfl).elim
    · exact (co12 _ hj).symm
    · exact co12 _ hi
    · exact (Nat.coprime_primes (prime _ hi) (prime _ hj)).mpr ne
  let K := Nat.chineseRemainderOfFinset r id T nz pair
  let M := ∏ q ∈ T, q
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have hco : K.val.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have he : K.val%q=r q%q := K.property q hq
    have base : (r q).Coprime q := by
      rcases Finset.mem_insert.mp hq with rfl|hq
      · simpa [r,h12] using (by decide : Nat.Coprime 5 12)
      · exact (res q hq).1
    change Nat.gcd K.val q=1
    rw [Nat.gcd_comm K.val q,Nat.gcd_rec q K.val,he,←Nat.gcd_rec q (r q),Nat.gcd_comm q]
    exact base
  obtain ⟨p,hpB,hp,hpM⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 65) hM hco
  have congr (q : ℕ) (hq : q ∈ T) : p ≡ r q [MOD q] :=
    (hpM.of_dvd (Finset.dvd_prod_of_mem id hq)).trans (K.property q hq)
  have h12p := congr 12 (Finset.mem_insert_self ..)
  have pmod : p%12=5 := by simpa [Nat.ModEq,r,h12] using h12p
  refine ⟨p,hpB,hp,pmod,?_,?_⟩
  · intro q hq
    have eqp := (ZMod.natCast_eq_natCast_iff p (r q) q).mpr (congr q (Finset.mem_insert_of_mem hq))
    rw [eqp]
    exact (res q hq).2
  · have he : (p:ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff p 2 3).mpr (by
        change p%3=2%3
        omega)
    rw [he]
    decide +kernel


/-- If the negative norm fails the square test, this primitive rational
orthogonal map cannot even send the input to an integral vector. -/
theorem incompatible_matrix {q p : ℕ} [Fact q.Prime] {D a b : ℤ}
    (M : Matrix (Fin 3) (Fin 3) ℤ) (hq : (q:ℤ) ∣ D)
    (rows : ∀ i, M i 0^2+M i 1^2+M i 2^2=D^2)
    (primitive : ∃ i j, ¬(q:ℤ) ∣ M i j) (he : a^2+b^2=2*(p:ℤ))
    (bad : ¬ IsSquare (-(2*(p:ZMod q)))) :
    ¬ (∀ i, D ∣ M i 0*a+M i 1*b) := by
  intro integral
  have hmod := congrArg (fun x : ℤ => (x:ZMod q)) he
  push_cast at hmod
  have hn : (a:ZMod q)^2+(b:ZMod q)^2 ≠ 0 := by
    intro hz
    apply bad
    rw [←hmod,hz,neg_zero]
    exact IsSquare.zero
  obtain ⟨r,hr⟩ := matrix_denominator_obstruction M hq rows primitive integral hn
  apply bad
  exact ⟨r,by rw [←hmod,←hr,pow_two]⟩

/-- An even denominator forces the whole numerator to be even, by reducing
the squared row lengths modulo four. -/
theorem primitive_denominator_odd {D : ℤ} (M : Matrix (Fin 3) (Fin 3) ℤ)
    (rows : ∀ i, M i 0^2+M i 1^2+M i 2^2=D^2)
    (primitive : ∃ i j, ¬(2:ℤ) ∣ M i j) : ¬(2:ℤ) ∣ D := by
  rintro ⟨k,hk⟩
  obtain ⟨i,j,hj⟩ := primitive
  have h4 : (4:ℤ) ∣ D^2 := ⟨k^2,by rw [hk]; ring⟩
  have dz : (D:ZMod 4)^2=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h4
  have hr := congrArg (fun x : ℤ => (x:ZMod 4)) (rows i)
  push_cast at hr
  rw [dz] at hr
  have tab : ∀ x y z : ZMod 4, x^2+y^2+z^2=0 → 2*x=0 ∧ 2*y=0 ∧ 2*z=0 := by decide +kernel
  obtain ⟨hx,hy,hz⟩ := tab _ _ _ hr
  have even (n : ℤ) (h : 2*(n:ZMod 4)=0) : (2:ℤ) ∣ n := by
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*n) 4).mp (by simpa using h)
    omega
  apply hj
  fin_cases j
  · exact even _ hx
  · exact even _ hy
  · exact even _ hz

end A301858Rotations

#print axioms A301858Rotations.reflect
#print axioms A301858Rotations.reflected_classes
#print axioms A301858Rotations.square_obstruction
#print axioms A301858Rotations.new_primes_in_each_class
#print axioms A301858Rotations.matrix_denominator_obstruction
#print axioms A301858Rotations.finite_denominators_miss
#print axioms A301858Rotations.incompatible_matrix
#print axioms A301858Rotations.primitive_denominator_odd

