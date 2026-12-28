import Splice

namespace Block

/-- Positions of the variables form a B4 set together with zero. -/
abbrev Idx := ℕ × ℕ × ℕ × ℕ × ℕ

def deg (m : Idx) := m.1+m.2.1+m.2.2.1+m.2.2.2.1+m.2.2.2.2
def loc (m : Idx) := m.1+17*m.2.1+70*m.2.2.1+95*m.2.2.2.1+100*m.2.2.2.2

def tuples : List Idx :=
  (List.range 5).flatMap fun i =>
  (List.range (5-i)).flatMap fun j =>
  (List.range (5-i-j)).flatMap fun k =>
  (List.range (5-i-j-k)).flatMap fun l =>
  (List.range (5-i-j-k-l)).map fun m => (i,j,k,l,m)

theorem member (i : Idx) (h : deg i ≤ 4) : i ∈ tuples := by
  obtain ⟨a,b,c,d,e⟩ := i
  simp only [deg] at h
  simp only [tuples,List.mem_flatMap,List.mem_range,List.mem_map]
  exact ⟨a,by omega,b,by omega,c,by omega,d,by omega,e,by omega,rfl⟩

theorem uniqueCodes : (tuples.map loc).Nodup := by
  set_option maxHeartbeats 4000000 in
    decide +kernel

theorem code_eq {i j : Idx} (a : deg i ≤ 4) (b : deg j ≤ 4) (h : loc i = loc j) :
    i = j :=
  List.inj_on_of_nodup_map uniqueCodes (member i a) (member j b) h

def B : ℕ := 2^136
def half : ℕ := 2^135
def rem (n : ℤ) : ℤ := (n + half) % B - half
def quot (n : ℤ) : ℤ := (n + half) / B
def scan : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, z => (rem z).natAbs + scan n (quot z)

theorem digit {a : ℤ} (h : a.natAbs < half) (q : ℤ) :
    rem (a + B*q) = a ∧ quot (a + B*q) = q := by
  have b : (B : ℤ) = 2*(half : ℤ) := by decide +kernel
  have l : 0 ≤ a+(half:ℤ) := by omega
  have r : a+(half:ℤ) < (B:ℤ) := by omega
  rw [rem,quot,add_right_comm,Int.add_mul_emod_self_left,
    Int.add_mul_ediv_left _ _ (by omega : (B:ℤ)≠0),
    Int.emod_eq_of_lt l r,Int.ediv_eq_zero_of_lt l r]
  simp

noncomputable section

structure Input where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  ha : |a| ≤ 1
  hb : |b| ≤ 1
  hc : |c| ≤ 1
  hd : |d| ≤ 1
  he : |e| ≤ 1

def val (x : Input) (i : Idx) : ℝ :=
  x.a^i.1*x.b^i.2.1*x.c^i.2.2.1*x.d^i.2.2.2.1*x.e^i.2.2.2.2

theorem val_bound (x : Input) (i : Idx) : |val x i| ≤ 1 := by
  simp only [val,abs_mul,abs_pow]
  have f {u v : ℝ} (a : u ≤ 1) (b : v ≤ 1) (c : 0 ≤ v) : u*v ≤ 1 :=
    (mul_le_of_le_one_left c a).trans b
  repeat' first | apply f | apply pow_le_one₀ | exact x.ha | exact x.hb | exact x.hc | exact x.hd | exact x.he | positivity

end
end Block
