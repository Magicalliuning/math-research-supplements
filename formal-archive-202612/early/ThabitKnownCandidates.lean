import FormalConjectures.Wikipedia.ThabitNumber

/-! Independently checkable exclusions for the exponent lists of multiplier 3 and 9
in Gary Barnes's Riesel table (2026-12-01 snapshot). The lists do not assert completeness.
Source: http://www.noprimeleftbehind.net/Riesel-primes-k300.htm -/

namespace ThabitKnownCandidates

open ThabitNumber (thabitNumber)

/-- Repeated squaring on the exponent in binary, keeping every intermediate value reduced. -/
private def powMod (a d : ℕ) : ℕ → ℕ
  | 0 => 1 % d
  | e + 1 =>
    let k := e+1
    let y := powMod a d (k/2)
    (y*y*(if k%2=1 then a else 1))%d
termination_by k => k

private theorem powMod_eq (a d k : ℕ) : powMod a d k = a^k % d := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [powMod]
    | succ e =>
      let k := e+1
      have ih' := ih (k/2) (by dsimp [k]; omega)
      have eqpow : a^k = (a^(k/2)*a^(k/2))*(if k%2=1 then a else 1) := by
        have split : k=k/2+k/2+k%2 := by omega
        calc a^k = a^(k/2+k/2+k%2) := congrArg _ split
             _ = _ := by
               by_cases he : k%2=1
               · simp [pow_add, he]
               · have hz : k%2=0 := by omega
                 simp [pow_add, hz]
      rw [powMod]
      change (powMod a d (k/2)*powMod a d (k/2)*(if k%2=1 then a else 1))%d = a^k%d
      rw [ih',eqpow]
      have hc := (((Nat.mod_modEq (a^(k/2)) d).mul (Nat.mod_modEq (a^(k/2)) d)).mul_right
        (if k%2=1 then a else 1))
      exact hc

private abbrev Triple (n : ℕ) := (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧
    (9*2^(2*n-1)-1).Prime

private def passes (c : ℕ × ℕ × ℕ) : Bool :=
  let (n,i,d) := c
  let e := if i=0 then n-1 else if i=1 then n else 2*n-1
  let a := if i<2 then 3 else 9
  2 ≤ d && d < 3*2^(min (n-1) 48)-1 && (a*powMod 2 d e)%d=1

/-- A proper divisor certificate for `a*2^e-1`, checked without constructing `2^e`. -/
private theorem composite {d a e : ℕ} (hd : 2 ≤ d) (hlt : d < a*2^e-1)
    (h : (a * powMod 2 d e)%d = 1) : ¬ (a*2^e-1).Prime := by
  rw [powMod_eq, Nat.mul_mod_mod] at h
  have hm : 1 ≡ a*2^e [MOD d] := by
    change 1%d = (a*2^e)%d; rw [Nat.mod_eq_of_lt (by omega : 1 < d),h]
  exact Nat.not_prime_of_dvd_of_lt hm.dvd' hd hlt

private theorem passes_sound {c : ℕ × ℕ × ℕ} (hc : passes c) : ¬ Triple c.1 := by
  obtain ⟨n,i,d⟩ := c
  change ¬Triple n
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hd,hle⟩,h⟩ := hc
  have big (e : ℕ) (he : n-1 ≤ e) : d < 3*2^e-1 := by
    exact lt_of_lt_of_le hle (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_right (by decide) ((Nat.min_le_left (n-1) 48).trans he))) 1)
  rintro ⟨hP,hQ,hR⟩
  by_cases hi : i=0
  · subst i; exact composite hd (big (n-1) le_rfl) (by simpa using h) hP
  by_cases hj : i=1
  · subst i; exact composite hd (big n (by omega)) (by simpa using h) hQ
  · have h2 : ¬i<2 := by omega
    have hh := big (2*n-1) (by omega)
    exact composite hd (by omega : d < 9*2^(2*n-1)-1) (by simpa [hi,hj,h2] using h) hR


/-- Positive exponents in the multiplier-3 row, with the classical indices included. -/
def thabitExponents : List ℕ := [
  1, 2, 3, 4, 6, 7, 11, 18, 34, 38, 43, 55, 64, 76, 94, 103, 143, 206, 216, 306, 324, 391,
  458, 470, 827, 1274, 3276, 4204, 5134, 7559, 12676, 14898, 18123, 18819, 25690, 26459,
  41628, 51387, 71783, 80330, 85687, 88171, 97063, 123630, 155930, 164987, 234760, 414840,
  584995, 702038, 727699, 992700, 1201046, 1232255, 2312734, 3136255, 4235414, 6090515,
  11484018, 11731850, 11895718, 16819291, 17748034, 18196595, 18924988, 20928756, 22103376,
  23157875]

/-- Odd exponents `k` in the multiplier-9 row correspond to `n=(k+1)/2`. -/
def thirdExponents : List ℕ := [
  1, 3, 7, 13, 15, 21, 43, 63, 99, 109, 159, 211, 309, 343, 415, 469, 781, 871, 939, 1551,
  3115, 3349, 5589, 5815, 5893, 7939, 8007, 11547, 12495, 22555, 23647, 35647, 83415, 103059,
  184999, 275859, 384243, 484975, 503893, 828709, 1010277, 1419855, 1481821, 2060941, 3259381,
  4005979, 4683555, 7479919, 7979119, 8128075]

def listed (n : ℕ) : Prop :=
  n ∈ thabitExponents ∨ n-1 ∈ thabitExponents ∨ 2*n-1 ∈ thirdExponents

/-- Each row consists of `n`, the candidate index (0,1,2), and its proper divisor. -/
private def certificates : List (ℕ × ℕ × ℕ) := [
  (8, 1, 13), (11, 0, 37), (12, 2, 7), (18, 0, 5), (19, 1, 71), (22, 0, 5), (32, 1, 11),
  (34, 0, 5), (35, 1, 53), (38, 0, 5), (39, 2, 7), (43, 0, 11), (44, 1, 13), (50, 0, 5),
  (55, 0, 61), (56, 1, 13), (64, 2, 23), (65, 1, 5), (76, 2, 743), (77, 1, 5), (80, 1, 13),
  (94, 0, 5), (95, 1, 19), (103, 0, 11), (104, 1, 13), (106, 0, 5), (143, 0, 11), (144, 2, 7),
  (155, 0, 37), (172, 1, 11), (206, 0, 5), (207, 2, 7), (208, 0, 2179), (216, 2, 7), (217, 1, 5),
  (235, 0, 23), (306, 0, 5), (307, 1, 2141), (324, 2, 7), (325, 1, 5), (391, 0, 12694590781),
  (392, 1, 11), (436, 1, 421), (458, 0, 5), (459, 2, 7), (470, 0, 5), (471, 2, 7), (776, 1, 13),
  (827, 0, 359), (828, 2, 7), (1274, 0, 5), (1275, 2, 7), (1558, 0, 5), (1675, 1, 23),
  (2795, 1, 19), (2908, 0, 23), (2947, 1, 53), (3276, 2, 7), (3277, 1, 5), (3970, 0, 5),
  (4004, 1, 13), (4204, 0, 1360450580521), (4205, 1, 5), (5134, 0, 5), (5135, 1, 19),
  (5774, 0, 5), (6248, 1, 13), (7559, 2, 191), (7560, 2, 7), (11278, 0, 5), (11824, 1, 181),
  (12676, 0, 23), (12677, 1, 5), (14898, 0, 5), (14899, 1, 269), (17824, 0, 23), (18123, 2, 7),
  (18124, 1, 181), (18819, 2, 7), (18820, 1, 313), (25690, 0, 5), (25691, 1, 19), (26459, 0, 23),
  (26460, 2, 7), (41628, 2, 7), (41629, 1, 5), (41708, 1, 13), (51387, 2, 7), (51388, 2, 137),
  (51530, 0, 5), (71783, 0, 11), (71784, 2, 7), (80330, 0, 5), (80331, 2, 7), (85687, 0, 193),
  (85688, 1, 13), (88171, 2, 26423), (88172, 1, 11), (92500, 1, 6073), (97063, 0, 11),
  (97064, 1, 13), (123630, 0, 5), (123631, 1, 101), (137930, 0, 5), (155930, 0, 5),
  (155931, 2, 7), (164987, 2, 23), (164988, 2, 7), (192122, 0, 5), (234760, 2, 23),
  (234761, 1, 5), (242488, 0, 23), (251947, 1, 23), (414355, 0, 61), (414840, 2, 7),
  (414841, 1, 5), (505139, 1, 19), (584995, 0, 23), (584996, 1, 13), (702038, 0, 5),
  (702039, 2, 7), (709928, 1, 13), (727699, 0, 346657), (727700, 1, 13), (740911, 1, 191),
  (992700, 2, 7), (992701, 1, 5), (1030471, 1, 191), (1201046, 0, 5), (1201047, 2, 7),
  (1232255, 0, 37), (1232256, 2, 7), (1629691, 0, 4547), (2002990, 0, 5), (2312734, 0, 5),
  (2312735, 1, 19), (2341778, 0, 5), (3136255, 0, 61), (3136256, 1, 13), (3739960, 0, 23),
  (3989560, 1, 23), (4064038, 0, 5), (4235414, 0, 5), (4235415, 2, 7), (6090515, 2, 43951),
  (6090516, 2, 7), (11484018, 0, 5), (11484019, 1, 47), (11731850, 0, 5), (11731851, 2, 7),
  (11895718, 0, 5), (11895719, 1, 19), (16819291, 0, 179), (16819292, 1, 11), (17748034, 0, 5),
  (17748035, 2, 47), (18196595, 2, 777857), (18196596, 2, 7), (18924988, 0, 307),
  (18924989, 1, 5), (20928756, 2, 7), (20928757, 1, 5), (22103376, 2, 7), (22103377, 1, 5),
  (23157875, 0, 23), (23157876, 2, 7)]

set_option maxRecDepth 16384 in
private theorem certificates_valid : certificates.all passes = true := by decide +kernel

private theorem excluded_by_rows (n : ℕ) (hn : n ∈ certificates.map Prod.fst) : ¬Triple n := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
  exact passes_sound ((List.all_eq_true.mp certificates_valid) c hc)


private def represented (n : ℕ) : Bool :=
  n ≤ 7 || (certificates.map Prod.fst).contains n

set_option maxRecDepth 16384 in
private theorem rows_cover :
    (thabitExponents.all fun k => represented k && represented (k+1)) = true ∧
    (thirdExponents.all fun k => represented ((k+1)/2)) = true := by decide +kernel

/-- No listed positive exponent or neighbor supplies all three primes beyond seven. -/
theorem excluded {n : ℕ} (hn : 7<n) (hl : listed n) :
    ¬ ((thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) := by
  have both (k : ℕ) (h : k ∈ thabitExponents) : represented k = true ∧ represented (k+1) = true := by
    simpa only [Bool.and_eq_true] using ((List.all_eq_true.mp rows_cover.1) k h)
  have hcheck : represented n = true := by
    rcases hl with h|h|h
    · exact (both n h).1
    · have he := (both (n-1) h).2
      simpa only [show n-1+1=n by omega] using he
    · have he := (List.all_eq_true.mp rows_cover.2) (2*n-1) h
      simpa only [show (2*n-1+1)/2=n by omega] using he
  simp only [represented, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
  exact excluded_by_rows n (hcheck.resolve_left (Nat.not_le.mpr hn))

#print axioms excluded
end ThabitKnownCandidates
