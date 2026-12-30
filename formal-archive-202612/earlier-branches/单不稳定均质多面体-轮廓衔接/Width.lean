import Facets

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {p : ℕ → P} {n : ℕ}

theorem Root.mark (r : Root p n) (s : Support p n) (b : ℝ) :
    ∃ i, 0 < i ∧ i<n ∧ 1/3 ≤ dot 1 b (p i) ∧ Bounds p n 1 b (dot 1 b (p i)) := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun j => dot 1 b (p j)) ⟨0,by simp⟩
  have d : Bounds p n 1 b (dot 1 b (p i)) :=
    fun j hj => h j (Finset.mem_range.mpr (by omega))
  have start : dot 1 b (p 0) = -1 := by simp [r.start,rootV,dot]
  have a := r.opposition s d 0 (Nat.zero_le _)
  rw [start] at a
  have l := Finset.mem_range.mp hi
  have e : p i ≠ p 0 := by intro e; rw [e,start] at a;norm_num at a
  have g : i≠0 := fun t => e (congrArg p t)
  have f : i≠n := fun t => e ((congrArg p t).trans r.last)
  exact ⟨i,by omega,by omega,by linarith,d⟩

/-- Choose the outermost corner in the closed right half-plane.
Its blocker must lie strictly on the left. -/
theorem Root.crossing (r : Root p n) (s : Support p n) :
    ∃ i j, i≤n ∧ j≤n ∧ 0 ≤ (p i).x ∧ (p j).x < 0 ∧
      1/9 ≤ dist2 O (p i) ∧ 0 ≤ Shadow.slope O (p i) (p j) := by
  classical
  obtain ⟨k,_,lk,xk,_⟩ := r.mark s 0
  simp only [dot,one_mul,zero_mul,add_zero] at xk
  let S := (Finset.range (n+1)).filter fun i => 0 ≤ (p i).x
  have mem (j : ℕ) (l : j≤n) (x : 0 ≤ (p j).x) : j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),x⟩
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image S (fun j => dist2 O (p j))
    ⟨k,mem k lk.le (by linarith)⟩
  obtain ⟨l,a⟩ := Finset.mem_filter.mp hi
  have li := Finset.mem_range.mp l
  have ne : p i ≠ p 0 := by intro e; rw [e,r.start] at a;norm_num [rootV] at a
  have g : i≠0 := fun t => ne (congrArg p t)
  have f : i≠n := fun t => ne ((congrArg p t).trans r.last)
  have rad : 1/9 ≤ dist2 O (p i) := by
    apply le_trans _ (h k (mem k lk.le (by linarith)))
    simp only [dist2,O,sub_zero]
    nlinarith [sq_nonneg (p k).y]
  have next : ∃ j, j≤n ∧ p i ≠ p j ∧ 0 ≤ Shadow.slope O (p i) (p j) := by
    rcases r.escape i (by omega) (by omega) with u|u
    · have e := nonzero (r.inside (i-1) (by omega))
      rw [show i-1+1=i by omega] at e
      exact ⟨i-1,by omega,e.symm,u⟩
    exact ⟨i+1,by omega,nonzero (r.inside i (by omega)),u⟩
  obtain ⟨j,lj,neq,t⟩ := next
  exact ⟨i,j,by omega,lj,a,lt_of_not_ge fun b =>
    (rise neq t).not_ge (h j (mem j lj b)),rad,t⟩

theorem vertical {u v : P} (a : 0 ≤ u.x) (b : v.x < 0)
    (d : 1/9 ≤ dist2 O u) (h : 0 ≤ Shadow.slope O u v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*u.x+t*v.x=0 ∧
      1/9 ≤ ((1-t)*u.y+t*v.y)^2 := by
  have e : 0 < u.x-v.x := by linarith
  let t := u.x/(u.x-v.x)
  have lo : 0 ≤ t := div_nonneg a e.le
  have hi : t ≤ 1 := (div_le_iff₀ e).mpr (by linarith)
  have z : (1-t)*u.x+t*v.x=0 := by unfold t;field_simp;ring
  refine ⟨t,lo,hi,z,d.trans ?_⟩
  simp only [dist2,Shadow.slope,O,sub_zero] at h ⊢
  linarith only [congrArg (fun r : ℝ => r^2) z,mul_nonneg lo h,
    sq_nonneg (t*(u.x-v.x)),sq_nonneg (t*(u.y-v.y))]

theorem Root.width (r : Root p n) (s : Support p n) {a b H : ℝ} (hp : 0 < H)
    (bound : Bounds p n a b H) : a^2+b^2 ≤ 90*H^2 := by
  have m := r.opposition s bound
  have al := bound 0 (Nat.zero_le _)
  have au := m 0 (Nat.zero_le _)
  rw [r.start] at al au
  simp only [dot,rootV] at al au
  have ha : a^2 ≤ 9*H^2 := by
    nlinarith only [mul_nonneg (show 0≤3*H-a by linarith) (show 0≤3*H+a by linarith)]
  obtain ⟨i,j,li,lj,xi,xj,d,h⟩ := r.crossing s
  obtain ⟨t,lo,hi,z,y⟩ := vertical xi xj d h
  let w := (1-t)*(p i).y+t*(p j).y
  have id : b*w = (1-t)*dot a b (p i)+t*dot a b (p j) := by
    unfold w dot; linarith only [congrArg (fun x : ℝ => a*x) z]
  have non := sub_nonneg.mpr hi
  have up : b*w ≤ 3*H := by
    linarith only [id,mul_le_mul_of_nonneg_left (bound i li) non,
      mul_le_mul_of_nonneg_left (bound j lj) lo,hp]
  have dn : -(3*H) ≤ b*w := by
    linarith only [id,mul_le_mul_of_nonneg_left (m i li) non,mul_le_mul_of_nonneg_left (m j lj) lo]
  have hw : 1/9 ≤ w^2 := y
  linarith only [ha,mul_le_mul_of_nonneg_left hw (sq_nonneg b),
    mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr dn)]

theorem normal (u v w : P) :
    Shadow.turn w u v = Shadow.turn O u v - dot (v.y-u.y) (u.x-v.x) w := by
  simp only [Shadow.turn,dot,O];ring

theorem gap {a b H : ℝ} {u : P} (hp : 0 < H) (e : dot a b u=H)
    (w : a^2+b^2 ≤ 90*H^2) : 1 ≤ 90*dist2 O u := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  simp only [dist2,O,sub_zero]
  unfold dot at e
  linarith only [congrArg (fun x : ℝ => x^2) e,
    mul_le_mul_of_nonneg_right w (add_nonneg (sq_nonneg u.x) (sq_nonneg u.y)),
    sq_nonneg (a*u.y-b*u.x)]

theorem Root.sideData (r : Root p n) (s : Support p n) (k : ℕ) (l : k<n) :
    1 ≤ 90*dist2 O (p k) ∧ 1 ≤ 90*dist2 O (p (k+1)) ∧
    0 ≤ Shadow.turn opposite (p k) (p (k+1)) := by
  let u := p k
  let v := p (k+1)
  let H := Shadow.turn O u v
  let a := v.y-u.y
  let b := u.x-v.x
  have hp : 0 < H := r.inside k l
  have d : Bounds p n a b H := by
    intro i hi
    exact sub_nonneg.mp ((normal u v (p i)) ▸ (show 0 ≤ Shadow.turn (p i) u v from
      r.corner i hi k l) : 0 ≤ H - dot a b (p i))
  have h := r.width s hp d
  refine ⟨gap hp (by simp only [dot,a,b,H,u,v,Shadow.turn,O];ring) h,
    gap hp (by simp only [dot,a,b,H,u,v,Shadow.turn,O];ring) h,?_⟩
  have j := r.opposition s d 0 (Nat.zero_le _)
  rw [r.start] at j
  change 0 ≤ Shadow.turn opposite u v
  rw [normal]
  change 0 ≤ H - dot a b opposite
  simp only [dot,opposite,rootV] at j ⊢
  linarith only [j]

theorem disk {u : P} {a r : ℝ} (pos : 0 < r) (e : u=atAngle a r)
    (d : 1 ≤ 90*dist2 O u) : 105 ≤ 1000*r := by
  rw [e] at d
  simp only [atAngle,dist2,O,sub_zero] at d
  nlinarith only [d,congrArg (fun x : ℝ => r^2*x) (sin_sq_add_cos_sq a),pos]

end
end Border
