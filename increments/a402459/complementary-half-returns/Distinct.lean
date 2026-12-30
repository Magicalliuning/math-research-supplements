import NoMeet

namespace HalfRepeat

theorem subchunk {X i j l : ℕ} (h : chunk X i l = chunk X j l)
    {r s : ℕ} (hs : s+r≤l) : chunk X (i+s) r = chunk X (j+s) r := by
  have hh := congrArg (fun v => (v%3^(s+r))/3^s) h
  unfold chunk at *
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hs),Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hs),
      pow_add,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at hh
  rw [pow_add,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  exact hh

theorem within {n X r i j : ℕ} {D a b : ℤ} (f : Data n X D a b) (h : Legal n X)
    (hr : 0<r) (hi : i<j) (hj : j+r≤2*n)
    (hh : (i+r≤n ∨ n≤i) ∧ (j+r≤n ∨ n≤j))
    (eq : chunk X i r = chunk X j r) : (3:ℤ)^r < 8*D^2 := by
  by_contra! hv
  rcases hh.1 with h1|h1
  · rcases hh.2 with h2|h2
    · exact low_distinct f h hi (by omega)
        (mark_eq h1 h2 eq (low_size f (by omega)) (low_size f (by omega)) hv)
    · exact opposite f (show i≤n by omega) (j:=j)
        (mark_eq h1 hj eq (low_size f (by omega)) (high_size f h2 (by omega)) hv)
  · exact high_distinct f h hi h1 (by omega)
      (mark_eq (by omega : i+r≤2*n) hj eq (high_size f h1 (by omega))
        (high_size f (by omega) (by omega)) hv)

/-- The two substrings can overlap each other and may both cross the middle. -/
theorem repeat_bound {n X l i j : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (h : Legal n X) (hl : 0<l) (hi : i<j) (hj : j+l≤2*n)
    (eq : chunk X i l = chunk X j l) : (3:ℤ)^l < (8*D^2)^3 := by
  let r := (l+2)/3
  let p := min l (n-j)
  let q := min l (n-i)
  have hs : ∃ s, s+r≤l ∧ (i+s+r≤n ∨ n≤i+s) ∧ (j+s+r≤n ∨ n≤j+s) := by
    by_cases h1 : r≤p
    · exact ⟨0,by omega,by omega,by omega⟩
    by_cases h2 : p+r≤q
    · exact ⟨p,by omega,by omega,by omega⟩
    exact ⟨q,by omega,by omega,by omega⟩
  obtain ⟨s,h0,h1,h2⟩ := hs
  have hb := within f h (by omega : 0<r) (by omega : i+s<j+s)
    (by omega) ⟨h1,h2⟩ (subchunk eq h0)
  have hp : (3:ℤ)^l ≤ (3^r)^3 := by
    rw [←pow_mul]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : l≤r*3)
  exact hp.trans_lt (pow_lt_pow_left₀ hb (by positivity) (by decide))

end HalfRepeat
