import OMAReductions.R_oeis_a301858_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The prime case of Sun's A301858. Arno's published uniqueness classification
is an explicit input of exactly one theorem. The other results are unconditional. -/

namespace A301858Prime

def PositiveThree (n : ℤ) : Prop :=
  ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ n=x^2+y^2+z^2

def SortedThree (n : ℤ) (t : ℤ × ℤ × ℤ) : Prop :=
  0≤t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ t.1^2+t.2.1^2+t.2.2^2=n

def evenExceptions : List ℕ := [2,6,10,14,22,30,42,46,58,70,78,142,190]

/-- One direction of the even part of Arno, Theorem 8. -/
def ArnoEven : Prop := ∀ N : ℕ, N%4=2 →
  (∃! t : ℤ × ℤ × ℤ, SortedThree (N:ℤ) t) → N ∈ evenExceptions

private theorem square_mod_four (x : ℤ) : x^2%4=x%2 := by
  let k := x/2
  by_cases h : x%2=0
  · have e : x=2*k := by dsimp [k]; omega
    rw [h,show x^2=4*k^2 by rw [e]; ring]
    omega
  · have e : x=2*k+1 := by dsimp [k]; omega
    rw [show x%2=1 by omega,show x^2=4*(k^2+k)+1 by rw [e]; ring]
    omega

private theorem pair_odd {p : ℕ} (hp : p%2=1) {a b : ℤ} (h : a^2+b^2=2*(p:ℤ)) :
    a%2=1 ∧ b%2=1 := by
  have ha := square_mod_four a
  have hb := square_mod_four b
  omega

private theorem ordered_pair {p : ℕ} (hs : ∃ u v : ℤ, (p:ℤ)=u^2+v^2) :
    ∃ a b : ℤ, 0≤a ∧ a≤b ∧ a^2+b^2=2*(p:ℤ) := by
  obtain ⟨u,v,h⟩ := hs
  have he : |u+v|^2+|u-v|^2=2*(p:ℤ) := by rw [sq_abs,sq_abs,h]; ring
  rcases le_total |u+v| |u-v| with hle|hle
  · exact ⟨_,_,abs_nonneg _,hle,he⟩
  · exact ⟨_,_,abs_nonneg _,hle,by rwa [add_comm]⟩

/-- Up to signs and exchanging coordinates there is at most one binary
representation of twice an odd prime. No representation count is assumed. -/
theorem sorted_pair_unique {p : ℕ} (hp : p.Prime) (hodd : p%2=1)
    {a b c d : ℤ} (ha : 0≤a) (hab : a≤b) (hc : 0≤c) (hcd : c≤d)
    (h1 : a^2+b^2=2*(p:ℤ)) (h2 : c^2+d^2=2*(p:ℤ)) : a=c ∧ b=d := by
  obtain ⟨oa,ob⟩ := pair_odd hodd h1
  obtain ⟨oc,od⟩ := pair_odd hodd h2
  have apos : 0<a := by omega
  have bpos : 0<b := by omega
  have cpos : 0<c := by omega
  have dpos : 0<d := by omega
  have npos : 0<2*(p:ℤ) := by exact_mod_cast Nat.mul_pos (by decide : 0<2) hp.pos
  have cop : IsCoprime (2:ℤ) (p:ℤ) := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).isCoprime
  have aodd : (a*d)%2=1 := by rw [Int.mul_emod,oa,od]; decide
  have bodd : (b*c)%2=1 := by rw [Int.mul_emod,ob,oc]; decide
  have prod : (p:ℤ) ∣ (a*d-b*c)*(a*d+b*c) := by
    refine ⟨2*(d^2-b^2),?_⟩
    linear_combination d^2*h1-b^2*h2
  have cap : a*d+b*c≤2*(p:ℤ) := by
    nlinarith only [h1,h2,sq_nonneg (a-d),sq_nonneg (b-c)]
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp prod with minus|plus
  · have det := Int.eq_zero_of_abs_lt_dvd (cop.mul_dvd (show 2 ∣ a*d-b*c by omega) minus)
      (abs_lt.mpr (by have := mul_pos apos dpos; have := mul_pos bpos cpos; omega))
    have lag : (a*c+b*d)^2+(a*d-b*c)^2=(2*(p:ℤ))^2 := by
      calc
        _ = (a^2+b^2)*(c^2+d^2) := by ring
        _ = _ := by rw [h1,h2]; ring
    rw [det,zero_pow (by decide : 2≠0),add_zero] at lag
    have fac : (a*c+b*d-2*(p:ℤ))*(a*c+b*d+2*(p:ℤ))=0 := by nlinarith only [lag]
    have dot : a*c+b*d=2*(p:ℤ) := by
      rcases mul_eq_zero.mp fac with e|e
      · linarith
      · have := mul_pos apos cpos; have := mul_pos bpos dpos; omega
    have zeros : (a-c)^2+(b-d)^2=0 := by nlinarith only [h1,h2,dot]
    have ac : (a-c)^2=0 := by nlinarith only [zeros,sq_nonneg (a-c),sq_nonneg (b-d)]
    have bd : (b-d)^2=0 := by nlinarith only [zeros,sq_nonneg (a-c),sq_nonneg (b-d)]
    exact ⟨sub_eq_zero.mp (by simpa using ac),sub_eq_zero.mp (by simpa using bd)⟩
  · have hdv := cop.mul_dvd (show 2 ∣ a*d+b*c by omega) plus
    have lo := Int.le_of_dvd (add_pos (mul_pos apos dpos) (mul_pos bpos cpos)) hdv
    have zeros : (a-d)^2+(b-c)^2=0 := by nlinarith only [h1,h2,cap,lo]
    have ad : (a-d)^2=0 := by nlinarith only [zeros,sq_nonneg (a-d),sq_nonneg (b-c)]
    have bc : (b-c)^2=0 := by nlinarith only [zeros,sq_nonneg (a-d),sq_nonneg (b-c)]
    have : a=d := sub_eq_zero.mp (by simpa using ad)
    have : b=c := sub_eq_zero.mp (by simpa using bc)
    omega

theorem unique_if_no_positive {p : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hs : ∃ u v : ℤ, (p:ℤ)=u^2+v^2) (hn : ¬PositiveThree (2*(p:ℤ))) :
    ∃! t : ℤ × ℤ × ℤ, SortedThree (2*(p:ℤ)) t := by
  obtain ⟨a,b,ha,hab,he⟩ := ordered_pair hs
  refine ⟨(0,a,b),⟨le_rfl,ha,hab,by simpa using he⟩,?_⟩
  rintro ⟨x,y,z⟩ ⟨hx,hxy,hyz,he'⟩
  change x^2+y^2+z^2=2*(p:ℤ) at he'
  change 0≤x at hx
  change x≤y at hxy
  change y≤z at hyz
  have e : x=0 := by
    by_contra ne
    exact hn ⟨x,y,z,ne,by omega,by omega,he'.symm⟩
  subst x
  have hpair : y^2+z^2=2*(p:ℤ) := by simpa using he'
  obtain ⟨rfl,rfl⟩ := sorted_pair_unique hp ho hxy hyz ha hab hpair he
  rfl

/-- Conditional bridge to the *actual* upstream target. The classification
argument is visible in the type and has not been added as an axiom. -/
theorem H1_of_arno (classification : ArnoEven) : OMA.R_oeis_a301858_R1.H1 := by
  intro p hp hb hm hs
  change PositiveThree (2*(p:ℤ))
  by_contra hn
  have hu := unique_if_no_positive hp (by omega) hs hn
  have mem := classification (2*p) (by omega) (by exact_mod_cast hu)
  simp [evenExceptions] at mem
  omega

private theorem split_five {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 5 ∣ a) :
    PositiveThree (a^2+b^2) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨3*k,4*k,b,by omega,by omega,hb,by rw [hk];ring⟩

/-- A Pythagorean split settles these two residue classes without Arno. -/
theorem represented_mod_five {p : ℕ} (ho : p%2=1) (h5 : p%5=2 ∨ p%5=3)
    (hs : ∃ u v : ℤ, (p:ℤ)=u^2+v^2) : PositiveThree (2*(p:ℤ)) := by
  obtain ⟨a,b,_,_,he⟩ := ordered_pair hs
  obtain ⟨oa,ob⟩ := pair_odd ho he
  have ha : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  have hz := congrArg (fun i : ℤ => (i : ZMod 5)) he
  push_cast at hz
  have table : ∀ x y : ZMod 5, (x^2+y^2=1 ∨ x^2+y^2=4) → x=0 ∨ y=0 := by decide +kernel
  have hres : (p:ZMod 5)=2 ∨ (p:ZMod 5)=3 := h5.imp
    (fun h => (ZMod.natCast_eq_natCast_iff p 2 5).mpr h)
    (fun h => (ZMod.natCast_eq_natCast_iff p 3 5).mpr h)
  have good : (a:ZMod 5)^2+(b:ZMod 5)^2=1 ∨ (a:ZMod 5)^2+(b:ZMod 5)^2=4 := by
    rcases hres with e|e
    · right; rw [hz,e]; decide
    · left; rw [hz,e]; decide
  rcases table a b good with ea|eb
  · rw [←he]
    exact split_five ha hb ((ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ea)
  · rw [←he,add_comm]
    exact split_five hb ha ((ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp eb)

theorem H1_progressions {p : ℕ} (hp : p%60=17 ∨ p%60=53)
    (hs : ∃ u v : ℤ, (p:ℤ)=u^2+v^2) : PositiveThree (2*(p:ℤ)) := by
  apply represented_mod_five (by omega) (by omega) hs

theorem unbounded_progressions (B : ℕ) :
    ∀ r ∈ ([17,53] : List ℕ), ∃ p > max B 65, p.Prime ∧ p%12=5 ∧ p%60=r ∧
      PositiveThree (2*(p:ℤ)) := by
  intro r hr
  simp at hr
  have hc : r.Coprime 60 := by rcases hr with rfl|rfl <;> decide
  obtain ⟨p,hl,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 65) (by decide : 60≠0) hc
  have hv : p%60=r := by
    change p%60=r%60 at hm
    rcases hr with rfl|rfl <;> omega
  have hres : p%60=17 ∨ p%60=53 := by omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hu⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  exact ⟨p,hl,hp,by omega,hv,H1_progressions hres ⟨u,v,by exact_mod_cast hu.symm⟩⟩


private theorem seven_turn {p : ℕ} {a b : ℤ}
    (h5 : ¬ (5:ℤ) ∣ (p:ℤ)) (h13 : ¬ (13:ℤ) ∣ (p:ℤ))
    (hab : a^2+b^2=2*(p:ℤ)) (hdiv : (7:ℤ) ∣ a-3*b) :
    PositiveThree (2*(p:ℤ)) := by
  obtain ⟨k,hk⟩ := hdiv
  have ha : a=3*b+7*k := by omega
  refine ⟨b+3*k,3*b+6*k,-2*k,?_,?_,?_,?_⟩
  · intro h
    have e : 2*(p:ℤ)=13*k^2 := by rw [←hab,ha,show b = -3*k by omega]; ring
    omega
  · intro h
    have e : 2*(p:ℤ)=5*k^2 := by rw [←hab,ha,show b = -2*k by omega]; ring
    omega
  · intro h
    have e : 2*(p:ℤ)=10*b^2 := by rw [←hab,ha,show k=0 by omega]; ring
    omega
  · rw [←hab,ha]
    ring

/-- A denominator-seven rotation supplies a nonzero ternary representation
in three further residue classes. A vanishing output would force 5 or 13 to divide p. -/
theorem represented_mod_seven {p : ℕ} (hp : p.Prime) (hb : 65<p)
    (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6) (hs : ∃ u v : ℤ, (p:ℤ)=u^2+v^2) :
    PositiveThree (2*(p:ℤ)) := by
  obtain ⟨a,b,_,_,he⟩ := ordered_pair hs
  have free (l : ℕ) (hl : 1<l) (hlt : l<p) : ¬ (l:ℤ) ∣ (p:ℤ) := by
    intro h
    have d : l ∣ p := by exact_mod_cast h
    have := (Nat.dvd_prime hp).mp d
    omega
  have turn (x y : ℤ) (h : x^2+y^2=2*(p:ℤ)) (c : (x:ZMod 7)-3*(y:ZMod 7)=0) :
      PositiveThree (2*(p:ℤ)) := by
    apply seven_turn (free 5 (by decide) (by omega)) (free 13 (by decide) (by omega)) h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x-3*y) 7).mp (by simpa using c)
  have table : ∀ t x y : ZMod 7, (t=3 ∨ t=5 ∨ t=6) → x^2+y^2=2*t →
      x-3*y=0 ∨ x+3*y=0 ∨ y-3*x=0 ∨ y+3*x=0 := by decide +kernel
  have hz := congrArg (fun z : ℤ => (z:ZMod 7)) he
  push_cast at hz
  have hres : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6 := by
    rcases h7 with e|e|e
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff p 3 7).mpr e)
    · exact Or.inr (Or.inl ((ZMod.natCast_eq_natCast_iff p 5 7).mpr e))
    · exact Or.inr (Or.inr ((ZMod.natCast_eq_natCast_iff p 6 7).mpr e))
  rcases table p a b hres hz with e|e|e|e
  · exact turn a b he e
  · exact turn a (-b) (by simpa using he) (by simpa using e)
  · exact turn b a (by rwa [add_comm]) e
  · exact turn b (-a) (by simpa [add_comm] using he) (by simpa using e)

theorem unbounded_seven_without_five (B : ℕ) :
    ∃ p > max B 65, p.Prime ∧ p%12=5 ∧ p%5=1 ∧ p%7=3 ∧ PositiveThree (2*(p:ℤ)) := by
  obtain ⟨p,hl,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 65)
    (by decide : 420≠0) (by decide : Nat.Coprime 101 420)
  change p%420=101%420 at hm
  have h7 : p%7=3 := by omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hu⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  exact ⟨p,hl,hp,by omega,by omega,h7,represented_mod_seven hp (by omega) (Or.inl h7)
    ⟨u,v,by exact_mod_cast hu.symm⟩⟩


/-- All admissible primes except six classes modulo 420 are settled by the
two explicit constructions, without assuming the classification theorem. -/
theorem H1_outside_six {p : ℕ} (hp : p.Prime) (hb : 65<p) (hm : p%12=5)
    (hsix : p%420 ∉ ([29,149,221,281,389,401] : List ℕ)) :
    PositiveThree (2*(p:ℤ)) := by
  have nonzero (l : ℕ) (hl : 1<l) (hlt : l<p) : p%l ≠ 0 := by
    intro he
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have table : ∀ x : Fin 420, x.val%12=5 → x.val%5≠0 → x.val%7≠0 →
      x.val ∉ ([29,149,221,281,389,401] : List ℕ) →
      (x.val%5=2 ∨ x.val%5=3) ∨ (x.val%7=3 ∨ x.val%7=5 ∨ x.val%7=6) := by
    decide +kernel
  have h5 := nonzero 5 (by decide) (by omega)
  have h7 := nonzero 7 (by decide) (by omega)
  have m5 : p%420%5=p%5 := by omega
  have m7 : p%420%7=p%7 := by omega
  have good := table ⟨p%420,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
    (by simpa only [m5] using h5) (by simpa only [m7] using h7) hsix
  change (p%420%5=2 ∨ p%420%5=3) ∨ (p%420%7=3 ∨ p%420%7=5 ∨ p%420%7=6) at good
  rw [m5,m7] at good
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hu⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have hs : ∃ x y : ℤ, (p:ℤ)=x^2+y^2 := ⟨u,v,by exact_mod_cast hu.symm⟩
  exact good.elim (fun h => represented_mod_five (by omega) h hs)
    (fun h => represented_mod_seven hp hb h hs)

end A301858Prime

#print axioms A301858Prime.sorted_pair_unique
#print axioms A301858Prime.unique_if_no_positive
#print axioms A301858Prime.H1_of_arno
#print axioms A301858Prime.represented_mod_five
#print axioms A301858Prime.H1_progressions
#print axioms A301858Prime.unbounded_progressions
#print axioms A301858Prime.represented_mod_seven
#print axioms A301858Prime.unbounded_seven_without_five
#print axioms A301858Prime.H1_outside_six
