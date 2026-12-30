/-!
# Unbounded 72/360-Periodic Covering Elimination for OEIS A402459 (`R3.H1.R1.H2`, `3 ≤ m ≤ 21`, ALL `v ∈ ℕ`)

Self-contained **zero-Mathlib** Lean 4.33.1 formal proof proving that for **every** exponent offset
`2 ≤ m ≤ 21` and **every unbounded `v ∈ ℕ`** (both even and odd `v`, arbitrarily large length
`L = 2 * (v + m) + 1`), the zero-remainder branch equation of OEIS A402459 (`R3.H1.R1.H2`):

  `2 * y^2 + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0)^2 + 3 * 3 ^ (2 * m))`

has **NO solution** `(v, y, u0)` with `3 ∤ u0`, `u0 % 4 = 3`, `3 ^ m ≤ u0^2`, `4 * u0 < 3 ^ m`,
and all ternary digits of `u0^2 + 2 * 3^m * u0` in `{0, 1}`.

This unconditionally pushes the lower bound on `m = n - v` in `R3.H1.R1.H2` all the way to
**`22 ≤ m`** (`224/224` digit-valid candidates across `2 ≤ m ≤ 21` eliminated for ALL `v ∈ ℕ`)
using 18 precomputed quadratic-residue bitmasks (`q ≤ 6481`, dividing `9^72 - 1` or `9^360 - 1`),
with zero `ZMod`, zero `Nat.Prime`, zero Euler criterion, zero `sorry`, zero `native_decide`,
zero custom axioms, and zero Mathlib dependency.
-/

namespace A402459.UnboundedCoveringM21

/-! ### 729-bit 6-trit digit-2 detector (`42` trits via 7 blocks) -/

def mask729 : Nat :=
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe4f27ffc9e4ffffffffff2793ffe4f27fffffffffffffffffffffffffffffc9e4fff93c9fffffffffe4f27ffc9e4

def hit6 (x : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask729 (x % 729)) 1) 1

def more6 : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, x => hit6 x || more6 k (x / 729)

private theorem mask729_sound : ∀ v : Fin 729, hit6 v.val = true →
    ((List.range 6).any fun i => Nat.beq (v.val / 3 ^ i % 3) 2) = true := by
  decide +kernel

private theorem mod_pow3_trit {x k i : Nat} (hi : i < k) :
    x % 3 ^ k / 3 ^ i % 3 = x / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    refine ⟨3 ^ (k - (i + 1)), ?_⟩
    rw [← Nat.pow_succ, ← Nat.pow_add, Nat.add_sub_of_le hi]
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

private theorem more6_sound : ∀ k v : Nat, more6 k v = true → ∃ i, v / 3 ^ i % 3 = 2
  | 0, _, h => False.elim (Bool.false_ne_true h)
  | k + 1, v, h => by
    rw [more6, Bool.or_eq_true] at h
    cases h with
    | inl h =>
      have hm : hit6 (v % 729) = true := by
        unfold hit6 at *; rw [Nat.mod_mod]; exact h
      have hspec := mask729_sound ⟨v % 729, Nat.mod_lt _ (by decide)⟩ hm
      rw [List.any_eq_true] at hspec
      have ⟨i, hi, he⟩ := hspec
      rw [List.mem_range] at hi
      refine ⟨i, ?_⟩
      have h729 : (729 : Nat) = 3 ^ 6 := by decide
      have he' : v % 3 ^ 6 / 3 ^ i % 3 = 2 := by
        simpa [h729] using Nat.eq_of_beq_eq_true he
      rw [← mod_pow3_trit hi]
      exact he'
    | inr h =>
      have ⟨i, he⟩ := more6_sound k (v / 729) h
      refine ⟨6 + i, ?_⟩
      have h729 : (729 : Nat) = 3 ^ 6 := by decide
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← h729]
      exact he

/-! ### Bitmask quadratic-residue covering system (zero Mathlib) -/

def getBit (mask v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask v) 1) 1

def powModRec (base mod : Nat) : Nat → Nat
  | 0 => 1 % mod
  | e + 1 => (powModRec base mod e * base) % mod

private theorem powModRec_eq (base mod : Nat) :
    ∀ e, powModRec base mod e = base ^ e % mod
  | 0 => by simp [powModRec]
  | e + 1 => by
    rw [powModRec, powModRec_eq base mod e, Nat.pow_succ, Nat.mod_mul_mod]

def masks72 : List (Nat × Nat) := [
  (5, 0x1a),
  (7, 0x2e),
  (13, 0x13ca),
  (17, 0x1462f),
  (19, 0x1ea1b),
  (37, 0x1343bdc2ca),
  (41, 0x167056a0e6f),
  (73, 0x1d6458e84f2171a26bf),
  (97, 0x1d6c5168ec0cf3037168a36bf),
  (193, 0x1de552ecc41971c9ea482f06f60f41257938e9823374aa7bf),
  (577, 0x1d6c79e8fd057b2977cc204e5d3c1124dc556be298a86378ed4eb7c0a40c984b4dc0eeccf337703b2d219302503ed72b71ec6151947d6aa3b24883cba720433ee94dea0bf179e36bf),
  (757, 0x134195d2db3a91c43ac142c6f37ab51f60ce17533f461d042b698a64c1117203aff6948fdb8bb969e0a33f0f709377bdeec90ef0fcc507969dd1dbf1296ff5c04e8883265196d420b862fccae87306f8ad5ecf6342835c23895cdb4ba982ca),
  (769, 0x1f74fc69d56af925444e733bd504306e68c2cb7a743e1715e6ce08c0b6885b5af98b629b611c5db2dc403d5804fc2ce5fa7343f201abc023b4dba3886d946d19f5ada116d03107367a8e87c2e5ed34316760c20abdcce7222a49f56ab963f2eff),
  (6481, 0x1f74f4e9d44bfb074eea6b3f771c0876ebd3d9bad13415d4747cafc8a1885ef1d9bfe4b5ef05b513e404b4682c6fc4e2fce2d7c39bf7c1233a8d2982675154ad4505b7d55ae31465d954206f344e2c3dfa62a2633e405b02b368f1fdca495a3bd5e97299e4f7481f27bf547fca269014171b8944312508b2fa5e6406c44319ce484eaa459e776c6c67b3501c26ea5ac7cd2466ca1aa2d1dc9ee049fa13689f4fd5b2f29b183ad2bc3d78e2226f14283b3e34d3895e8ffd674138c10e4f3ab735464d7184d4132f0ffae15e5ce3a8a77c10fdb7d6444ad75743b018530608ae4224dead9d298e40e036843ae62909b61b5f38ed5adac22a5be0cac0942f2dc9d0c120e1fb9132caef2dd2f45c7b4af9c872dfb43e6422adc23a79d3b8ed9968d7c3461acafa51e910871138136e0d6f6987f9d02249057d982c14fb8b25dcc1d56ccf3c9b7639ad1e87aa379b44b39f48174cd5a1f89a903059f68440b90035bc1f58966b4e3d89ae6d7181d575ecd85c40a41783600e0152cbd437b336f63ccc607061e67ea78a6bec42043eb3f4895ddf91f82e65fa6741f89fbba912fcd7c204237d651e57e67860e06333c6f6ccdec2bd34a807006c1e825023a1b37aeab818eb67591bc72d6691af83dac009d02216f9a0c09591f85ab32e812f9cd22d9ec55e178b59c6ed93cf336ab833ba4d1df283419bea092440b9fe196f6b076c81c88e108978a5f535862c3eb1699b71dcb9e5c43b544267c2dfb4e139f52de3a2f4bb4f7534c89df8704830b93b4f429035307da54435b5ab71cfad86d9094675c216c07027194b9b57b2442751060ca180dc2eaeb52226bedbf083ee515c73a7a875ff0f4c82b218eb262aced5cf270831c82e6bff17a91cb2c7cdc1428f644471ebc3d4b5c18d94f4dabf2f916c85f9207793b8b4558536624b3e35a5764380acde63636ee79a25572127398c22360267a5f4d10a48c2291d8e828096453fe2afde4f812ef27994e97abdc5a9253bf8f16cd40da027cc645465fbc34722cf6042a9ba628c75aabeda0a2b52a8ae64194b15cc483efd9c3eb473f4723f634162d2027c8ada0f7ad27fd9b8f7a118513f53e2e2ba82c8b5d9bcbd76e1038eefcd65772e0dfd22b972f2eff)
]

def masks360 : List (Nat × Nat) :=
  (11, 0x38b) :: (31, 0x243a8f6e) :: (61, 0x11d832d7eb4c1b8a) ::
  (181, 0x11d03bd5c8609b3296d70f7ef0eb694cd90613abdc0b8a) :: masks72

def checkMaskEntry (period : Nat) (qm : Nat × Nat) : Bool :=
  Nat.blt 1 qm.1 &&
  Nat.beq (powModRec 9 qm.1 period) 1 &&
  (List.range qm.1).all fun y => getBit qm.2 ((2 * y * y + 1) % qm.1)

set_option maxHeartbeats 0 in
private theorem masks72_valid : masks72.all (checkMaskEntry 72) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem masks360_valid : masks360.all (checkMaskEntry 360) = true := by
  decide +kernel

private theorem checkMaskEntry_sound {period q mask : Nat}
    (h : checkMaskEntry period (q, mask) = true) :
    0 < q ∧ 9 ^ period % q = 1 ∧ ∀ y : Nat, getBit mask ((2 * y * y + 1) % q) = true := by
  unfold checkMaskEntry at h
  simp only [Bool.and_eq_true] at h
  have hq1 : 1 < q := Nat.blt_eq.mp h.1.1
  have hper : 9 ^ period % q = 1 := by
    rw [← powModRec_eq]; exact Nat.eq_of_beq_eq_true h.1.2
  have hall := List.all_eq_true.mp h.2
  refine ⟨by omega, hper, fun y => ?_⟩
  have hmod : (2 * y * y + 1) % q = (2 * (y % q) * (y % q) + 1) % q := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hmod]
  exact hall (y % q) (List.mem_range.mpr (Nat.mod_lt y (by omega)))

private theorem pow9_mod_period {period q : Nat} (hq : 9 ^ period % q = 1) (v : Nat) :
    9 ^ v % q = 9 ^ (v % period) % q := by
  by_cases hp0 : period = 0
  · subst hp0; simp
  have hk : ∀ k : Nat, 9 ^ (period * k) % q = 1 % q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show period * (k + 1) = period * k + period by grind,
          Nat.pow_add, Nat.mul_mod, ih, hq, Nat.mod_mul_mod, Nat.one_mul]
  have hv : v = period * (v / period) + v % period := (Nat.div_add_mod v period).symm
  calc 9 ^ v % q = 9 ^ (period * (v / period) + v % period) % q := by rw [← hv]
    _ = 9 ^ (v % period) % q := by
        rw [Nat.pow_add, Nat.mul_mod, hk (v / period), Nat.mod_mul_mod, Nat.one_mul, Nat.mod_mod]

def hitAny (cur : List (Nat × Nat × Nat)) : Bool :=
  cur.any fun (_, mask, val) => !getBit mask val

def stepCur (cur : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  cur.map fun (q, mask, val) => (q, mask, (9 * val) % q)

def coverLoop : Nat → List (Nat × Nat × Nat) → Bool
  | 0, _ => true
  | rem + 1, cur => hitAny cur && coverLoop rem (stepCur cur)

def curAt (M s : Nat) (ms : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  ms.map fun (q, mask) => (q, mask, (9 ^ s * M) % q)

def coverWith (period : Nat) (ms : List (Nat × Nat)) (M : Nat) : Bool :=
  coverLoop period (ms.map fun (q, mask) => (q, mask, M % q))

private theorem stepCur_curAt (M s : Nat) (ms : List (Nat × Nat)) :
    stepCur (curAt M s ms) = curAt M (s + 1) ms := by
  induction ms with
  | nil => rfl
  | cons qm tl ih =>
    match qm with
    | (q, mask) =>
      simp only [stepCur, curAt, List.map_cons, List.cons.injEq]
      refine ⟨?_, by simpa [stepCur, curAt] using ih⟩
      simp only [Prod.mk.injEq, true_and]
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_succ']

private theorem coverLoop_sound (M : Nat) (ms : List (Nat × Nat)) :
    ∀ (rem s : Nat), coverLoop rem (curAt M s ms) = true →
      ∀ r, s ≤ r → r < s + rem →
        ∃ qm ∈ ms, getBit qm.2 ((9 ^ r * M) % qm.1) = false
  | 0, _, _, _, hr1, hr2 => by omega
  | rem + 1, s, hok, r, hr1, hr2 => by
    unfold coverLoop at hok
    rw [Bool.and_eq_true] at hok
    by_cases hrs : r = s
    · subst hrs
      have hhit := List.any_eq_true.mp hok.1
      have ⟨t, ht_mem, ht_bad⟩ := hhit
      rw [curAt, List.mem_map] at ht_mem
      have ⟨qm, hqm_mem, hqm_eq⟩ := ht_mem
      subst hqm_eq
      exact ⟨qm, hqm_mem, by simpa using ht_bad⟩
    · rw [stepCur_curAt] at hok
      exact coverLoop_sound M ms rem (s + 1) hok.2 r (by omega) (by omega)

private theorem coverWith_impossible {period M v y : Nat} {ms : List (Nat × Nat)}
    (hp : 0 < period)
    (hvalid : ms.all (checkMaskEntry period) = true)
    (hcov : coverWith period ms M = true)
    (heq : 2 * y * y + 1 = 3 ^ (2 * v) * M) : False := by
  have hinit : ms.map (fun (q, mask) => (q, mask, M % q)) = curAt M 0 ms := by
    simp [curAt]
  unfold coverWith at hcov
  rw [hinit] at hcov
  have hv_lt : v % period < period := Nat.mod_lt v hp
  have ⟨qm, hqm_mem, hbad⟩ := coverLoop_sound M ms period 0 hcov (v % period) (Nat.zero_le _) (by omega)
  have hspec := checkMaskEntry_sound (List.all_eq_true.mp hvalid qm hqm_mem)
  have h9v : 3 ^ (2 * v) = 9 ^ v := by
    rw [Nat.pow_mul]
  have hmod : (2 * y * y + 1) % qm.1 = (9 ^ (v % period) * M) % qm.1 := by
    rw [heq, h9v, Nat.mul_mod, pow9_mod_period hspec.2.1 v, ← Nat.mul_mod]
  have hgood := hspec.2.2 y
  rw [hmod, hbad] at hgood
  exact Bool.false_ne_true hgood

/-! ### 3-adic tree walk covering all `2 ≤ m ≤ 21` simultaneously -/

def checkCand (P1 r : Nat) : Bool :=
  if r % 4 != 3 || r * r < P1 || P1 ≤ 4 * r then true
  else
    let w := r * r + 2 * P1 * r
    if more6 7 w then true
    else
      let M := 2 * (P1 + r) * (P1 + r) + 3 * P1 * P1
      coverWith 72 masks72 M || coverWith 360 masks360 M

def walkTree : Nat → Nat → Nat → Bool
  | 0, P, r => checkCand (3 * P) r
  | rem + 1, P, r =>
    checkCand (3 * P) r &&
    (let P' := 3 * P
     let go (r' : Nat) : Bool :=
       if (r' * r' / P) % 3 == 2 then true
       else walkTree rem P' r'
     go r && go (r + P) && go (r + 2 * P))

private theorem checkCand_impossible {m u0 v y : Nat}
    (hu0_4 : u0 % 4 = 3)
    (hu0_sq : 3 ^ m ≤ u0 * u0)
    (h4u0 : 4 * u0 < 3 ^ m)
    (hdig : ∀ i : Nat, (u0 * u0 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1)
    (heq : 2 * y * y + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) * (3 ^ m + u0) + 3 * 3 ^ (2 * m)))
    (hchk : checkCand (3 ^ m) u0 = true) : False := by
  unfold checkCand at hchk
  have hcond : (u0 % 4 != 3 || decide (u0 * u0 < 3 ^ m) || decide (3 ^ m ≤ 4 * u0)) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
    omega
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  cases hm : more6 7 (u0 * u0 + 2 * 3 ^ m * u0) with
  | true =>
    have ⟨i, hi⟩ := more6_sound 7 _ hm
    have := hdig i
    omega
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk
    have hP2 : 3 ^ m * 3 ^ m = 3 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
    rw [show 3 * 3 ^ m * 3 ^ m = 3 * 3 ^ (2 * m) by rw [Nat.mul_assoc, hP2]] at hchk
    cases hchk with
    | inl h72 => exact coverWith_impossible (by decide) masks72_valid h72 heq
    | inr h360 => exact coverWith_impossible (by decide) masks360_valid h360 heq

private theorem child_mod (x P : Nat) (hP : 0 < P) :
    x % (3 * P) = x % P ∨ x % (3 * P) = x % P + P ∨ x % (3 * P) = x % P + 2 * P := by
  have hdiv := Nat.div_add_mod (x % (3 * P)) P
  have hmod : x % (3 * P) % P = x % P := Nat.mod_mod_of_dvd x (Nat.dvd_mul_left P 3)
  have hq : x % (3 * P) / P < 3 := by
    apply (Nat.div_lt_iff_lt_mul hP).mpr
    rw [Nat.mul_comm]
    exact Nat.mod_lt x (by omega)
  rw [hmod] at hdiv
  match hqv : x % (3 * P) / P with
  | 0 => left; rw [hqv] at hdiv; omega
  | 1 => right; left; rw [hqv] at hdiv; omega
  | 2 => right; right; rw [hqv] at hdiv; omega
  | _ + 3 => omega

private theorem low_trit_eq {m k u0 : Nat} (hkm : k < m) :
    ((u0 % 3 ^ (k + 1)) * (u0 % 3 ^ (k + 1))) / 3 ^ k % 3 =
      (u0 * u0 + 2 * 3 ^ m * u0) / 3 ^ k % 3 := by
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  have hmod_sq : ((u0 % 3 ^ (k + 1)) * (u0 % 3 ^ (k + 1))) % 3 ^ (k + 1) = (u0 * u0) % 3 ^ (k + 1) := by
    rw [← Nat.mul_mod]
  have hdvd : 3 ^ (k + 1) ∣ 2 * 3 ^ m * u0 := by
    have hpow : 3 ^ (k + 1) ∣ 3 ^ m := ⟨3 ^ (m - (k + 1)), by rw [← Nat.pow_add, Nat.add_sub_of_le hkm]⟩
    have h1 : 3 ^ (k + 1) ∣ 2 * 3 ^ m := Nat.dvd_trans hpow (Nat.dvd_mul_left _ 2)
    exact Nat.dvd_trans h1 (Nat.dvd_mul_right _ u0)
  have hmod_add : (u0 * u0 + 2 * 3 ^ m * u0) % 3 ^ (k + 1) = (u0 * u0) % 3 ^ (k + 1) := by
    have ⟨c, hc⟩ := hdvd
    rw [hc, Nat.add_mul_mod_self_left]
  rw [← mod_pow3_trit hk1, hmod_sq, ← hmod_add, mod_pow3_trit hk1]

private theorem walkTree_sound :
    ∀ (rem k P r : Nat), P = 3 ^ k →
      walkTree rem P r = true →
      ∀ {m u0 v y : Nat},
        k + 1 ≤ m → m ≤ k + 1 + rem →
        u0 % P = r →
        u0 % 4 = 3 → 3 ^ m ≤ u0 * u0 → 4 * u0 < 3 ^ m →
        (∀ i : Nat, (u0 * u0 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1) →
        2 * y * y + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) * (3 ^ m + u0) + 3 * 3 ^ (2 * m)) →
        False
  | 0, k, P, r, hP, hwalk, m, u0, v, y, hm1, hm2, hmod, hu4, hsq, h4u, hdig, heq => by
    have hm_eq : m = k + 1 := by omega
    subst hm_eq
    have hP1 : 3 * P = 3 ^ (k + 1) := by rw [hP, Nat.pow_succ']
    have hu_lt : u0 < P := by omega
    have hr_eq : r = u0 := by rw [← hmod, Nat.mod_eq_of_lt hu_lt]
    unfold walkTree at hwalk
    rw [hP1, hr_eq] at hwalk
    exact checkCand_impossible hu4 hsq h4u hdig heq hwalk
  | rem + 1, k, P, r, hP, hwalk, m, u0, v, y, hm1, hm2, hmod, hu4, hsq, h4u, hdig, heq => by
    unfold walkTree at hwalk
    simp only [Bool.and_eq_true] at hwalk
    by_cases hmk : m = k + 1
    · subst hmk
      have hP1 : 3 * P = 3 ^ (k + 1) := by rw [hP, Nat.pow_succ']
      have hu_lt : u0 < P := by omega
      have hr_eq : r = u0 := by rw [← hmod, Nat.mod_eq_of_lt hu_lt]
      have hchk := hwalk.1
      rw [hP1, hr_eq] at hchk
      exact checkCand_impossible hu4 hsq h4u hdig heq hchk
    · have hkm : k < m := by omega
      have hPpos : 0 < P := by rw [hP]; exact Nat.pow_pos (by decide)
      have hP' : 3 * P = 3 ^ (k + 1) := by rw [hP, Nat.pow_succ']
      have htrit : ((u0 % (3 * P)) * (u0 % (3 * P)) / P) % 3 ≤ 1 := by
        rw [hP', hP, low_trit_eq hkm]
        exact hdig k
      have hne2 : (((u0 % (3 * P)) * (u0 % (3 * P)) / P % 3) == 2) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      have hchild := child_mod u0 P hPpos
      rw [hmod] at hchild
      have hsub : walkTree rem (3 * P) (u0 % (3 * P)) = true := by
        cases hchild with
        | inl h =>
          have hb := hwalk.2.1.1
          rw [← h, hne2] at hb; simpa using hb
        | inr h =>
          cases h with
          | inl h =>
            have hb := hwalk.2.1.2
            rw [← h, hne2] at hb; simpa using hb
          | inr h =>
            have hb := hwalk.2.2
            rw [← h, hne2] at hb; simpa using hb
      exact walkTree_sound rem (k + 1) (3 * P) (u0 % (3 * P)) hP' hsub
        (by omega) (by omega) rfl hu4 hsq h4u hdig heq

/-! ### Kernel verification of `2 ≤ m ≤ 21` split across `16` mod-81 subtrees -/

set_option maxHeartbeats 0 in
private theorem kernel_small : walkTree 2 3 1 = true ∧ walkTree 2 3 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in private theorem k81_1 : walkTree 16 81 1 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_2 : walkTree 16 81 2 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_11 : walkTree 16 81 11 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_16 : walkTree 16 81 16 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_19 : walkTree 16 81 19 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_26 : walkTree 16 81 26 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_29 : walkTree 16 81 29 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_35 : walkTree 16 81 35 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_46 : walkTree 16 81 46 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_52 : walkTree 16 81 52 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_55 : walkTree 16 81 55 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_62 : walkTree 16 81 62 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_65 : walkTree 16 81 65 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_70 : walkTree 16 81 70 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_79 : walkTree 16 81 79 = true := by decide +kernel
set_option maxHeartbeats 0 in private theorem k81_80 : walkTree 16 81 80 = true := by decide +kernel

private theorem valid81_cases : ∀ r : Fin 81,
    r.val % 3 ≠ 0 →
    (r.val * r.val) % 3 ≤ 1 →
    (r.val * r.val / 3) % 3 ≤ 1 →
    (r.val * r.val / 9) % 3 ≤ 1 →
    (r.val * r.val / 27) % 3 ≤ 1 →
    r.val ∈ ([1, 2, 11, 16, 19, 26, 29, 35, 46, 52, 55, 62, 65, 70, 79, 80] : List Nat) := by
  decide +kernel

/-- **Main Unbounded Theorem**: For EVERY `2 ≤ m ≤ 21` and EVERY unbounded `v : Nat`,
there is NO solution to `2 * y^2 + 1 = 3^(2*v) * (2*(3^m + u0)^2 + 3 * 3^(2*m))`
satisfying the `R3.H1.R1.H2` zero-remainder digit and range invariants. -/
theorem no_zero_rem_m_le_21 {m u0 v y : Nat}
    (hm_lo : 2 ≤ m) (hm_hi : m ≤ 21)
    (hu0_3 : u0 % 3 ≠ 0) (hu0_4 : u0 % 4 = 3)
    (hu0_sq : 3 ^ m ≤ u0 * u0) (h4u0 : 4 * u0 < 3 ^ m)
    (hdig : ∀ i : Nat, (u0 * u0 + 2 * 3 ^ m * u0) / 3 ^ i % 3 ≤ 1)
    (heq : 2 * y * y + 1 = 3 ^ (2 * v) * (2 * (3 ^ m + u0) * (3 ^ m + u0) + 3 * 3 ^ (2 * m))) :
    False := by
  by_cases hsm : m ≤ 4
  · have hlt3 : u0 % 3 < 3 := Nat.mod_lt u0 (by decide)
    match hmod3 : u0 % 3 with
    | 0 => exact absurd hmod3 hu0_3
    | 1 => exact walkTree_sound 2 1 3 1 rfl kernel_small.1 hm_lo hsm hmod3 hu0_4 hu0_sq h4u0 hdig heq
    | 2 => exact walkTree_sound 2 1 3 2 rfl kernel_small.2 hm_lo hsm hmod3 hu0_4 hu0_sq h4u0 hdig heq
    | _ + 3 => omega
  · have hm5 : 5 ≤ m := by omega
    have hr_lt : u0 % 81 < 81 := Nat.mod_lt u0 (by decide)
    have hr_3 : (u0 % 81) % 3 ≠ 0 := by
      have : (u0 % 81) % 3 = u0 % 3 := Nat.mod_mod_of_dvd u0 (by decide : 3 ∣ 81)
      rw [this]; exact hu0_3
    have htrit : ∀ k, k < 4 → ((u0 % 81) * (u0 % 81) / 3 ^ k) % 3 ≤ 1 := by
      intro k hk
      have h81 : (81 : Nat) = 3 ^ 4 := by decide
      have hmod1 : ((u0 % 81) * (u0 % 81)) % 3 ^ 4 = (u0 * u0) % 3 ^ 4 := by
        rw [h81, ← Nat.mul_mod]
      have hdvd : 3 ^ 4 ∣ 2 * 3 ^ m * u0 := by
        have hp : 3 ^ 4 ∣ 3 ^ m := ⟨3 ^ (m - 4), by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]⟩
        exact Nat.dvd_trans (Nat.dvd_trans hp (Nat.dvd_mul_left _ 2)) (Nat.dvd_mul_right _ u0)
      have hmod2 : (u0 * u0 + 2 * 3 ^ m * u0) % 3 ^ 4 = (u0 * u0) % 3 ^ 4 := by
        have ⟨c, hc⟩ := hdvd; rw [hc, Nat.add_mul_mod_self_left]
      rw [← mod_pow3_trit hk, hmod1, ← hmod2, mod_pow3_trit hk]
      exact hdig k
    have hmem := valid81_cases ⟨u0 % 81, hr_lt⟩ hr_3
      (by simpa using htrit 0 (by decide))
      (by simpa using htrit 1 (by decide))
      (by simpa using htrit 2 (by decide))
      (by simpa using htrit 3 (by decide))
    have h81_ok : walkTree 16 81 (u0 % 81) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have go : ∀ r, r = 1 ∨ r = 2 ∨ r = 11 ∨ r = 16 ∨ r = 19 ∨ r = 26 ∨ r = 29 ∨ r = 35 ∨
          r = 46 ∨ r = 52 ∨ r = 55 ∨ r = 62 ∨ r = 65 ∨ r = 70 ∨ r = 79 ∨ r = 80 →
          walkTree 16 81 r = true := by
        intro r hr
        match hr with
        | Or.inl h => rw [h]; exact k81_1
        | Or.inr (Or.inl h) => rw [h]; exact k81_2
        | Or.inr (Or.inr (Or.inl h)) => rw [h]; exact k81_11
        | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; exact k81_16
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => rw [h]; exact k81_19
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => rw [h]; exact k81_26
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) => rw [h]; exact k81_29
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) => rw [h]; exact k81_35
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))) => rw [h]; exact k81_46
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))) => rw [h]; exact k81_52
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))) => rw [h]; exact k81_55
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))) => rw [h]; exact k81_62
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))) => rw [h]; exact k81_65
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))) => rw [h]; exact k81_70
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))) => rw [h]; exact k81_79
        | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))) => rw [h]; exact k81_80
      exact go (u0 % 81) hmem
    exact walkTree_sound 16 4 81 (u0 % 81) rfl h81_ok hm5 hm_hi rfl hu0_4 hu0_sq h4u0 hdig heq

end A402459.UnboundedCoveringM21

#print axioms A402459.UnboundedCoveringM21.no_zero_rem_m_le_21
