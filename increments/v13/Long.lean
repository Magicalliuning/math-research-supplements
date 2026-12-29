import Fork

noncomputable section
namespace V13
variable {ι : Type} {v : ι → E} {r x : ι} {n : ℕ}

theorem shortest {k j : ℕ} (notThere : ¬within v r x n) (sum : k+j=n+1)
    {y} (tail : within v y x j) (p : 0 < k) : ¬within v r y (k-1) := by
  intro skip
  have h := skip.join tail
  rw [show k-1+j=n by omega] at h
  exact notThere h

theorem shortestPrefix {k : ℕ} {i j : ι} (nr : ¬within v r j k)
    (path : within v r i k) : i ≠ j := by rintro rfl; exact nr path

theorem within.last {i j : ι} (p : within v i j (n+1)) :
    ∃ k, within v i k n ∧ edge v k j := by
  induction n generalizing i with
  | zero =>
    obtain ⟨k,e,r⟩ := p
    change k = j at r
    subst k; exact ⟨i,rfl,e⟩
  | succ n ih =>
    obtain ⟨l,w,t⟩ := p
    obtain ⟨k,q,e⟩ := ih t
    exact ⟨k,⟨l,w,q⟩,e⟩

theorem within.one {s t : ι} (p : edge v s t) : within v s t 1 := ⟨_,p,rfl⟩

theorem within.self (v : ι → E) (i : ι) : within v i i 0 := rfl

/-- With at most seven labels there must be a vertex that needs six steps. -/
theorem depthSix [Fintype ι] (h : Shape v) (size : Fintype.card ι ≤ 7)
    (m : monoAt (hull v) (v r)) : ∃ i, ¬within v r i 5 := by
  classical
  by_contra! reach
  obtain ⟨x,far⟩ := depthFive h (by omega) m
  obtain ⟨a,ra,b,ab,c,bc,d,cd,t,dx,e⟩ := reach x
  change t = x at e; subst t
  obtain ⟨f,rf,af,bf⟩ := escape133 h.body (rootNe h.body m) ra ab
  have step := @within.one ι v
  have same := within.self v
  have A := step ra
  have B := A.join (step ab)
  have C := B.join (step bc)
  have D := C.join (step cd)
  have na : ¬within v r a 0 :=
    shortest far (k:=1) rfl ((step ab).join ((step bc).join ((step cd).join (step dx)))) (by decide)
  have nb : ¬within v r b 1 :=
    shortest far (k:=2) rfl ((step bc).join ((step cd).join (step dx))) (by decide)
  have nc : ¬within v r c 2 :=
    shortest far (k:=3) rfl ((step cd).join (step dx)) (by decide)
  have nd : ¬within v r d 3 :=
    shortest far (k:=4) rfl (step dx) (by decide)
  have Fs : f ≠ r ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ x := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rintro rfl; exact rf (edge_self _ _)
    · rintro rfl; exact rf ra
    · rintro rfl; exact af ((step ab).pad (by decide))
    · rintro rfl; exact bf ((step bc).pad (by decide))
    · rintro rfl; exact bf (((step bc).join (step cd)).pad (by decide))
    · rintro rfl; exact bf ((step bc).join ((step cd).join (step dx)))
  let U : Finset ι := {f,r,a,b,c,d,x}
  have card : U.card = 7 := by
    unfold U
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact Fs)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨shortestPrefix na (same _),shortestPrefix nb ((same _).pad (by decide)),
        shortestPrefix nc ((same _).pad (by decide)),shortestPrefix nd ((same _).pad (by decide)),
        shortestPrefix far ((same _).pad (by decide))⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨shortestPrefix nb A,shortestPrefix nc (A.pad (by decide)),
        shortestPrefix nd (A.pad (by decide)),shortestPrefix far (A.pad (by decide))⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨shortestPrefix nc B,shortestPrefix nd (B.pad (by decide)),
        shortestPrefix far (B.pad (by decide))⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨shortestPrefix nd C,shortestPrefix far (C.pad (by decide))⟩)]
    rw [Finset.card_pair (shortestPrefix far D)]
  have all (i) : i ∈ U := by
    have le := U.card_le_univ
    rw [Finset.eq_univ_of_card U (by omega)]
    exact Finset.mem_univ _
  have unreachable (k : ℕ) (le : k ≤ 5) : ¬within v r f k := by
    induction k with
    | zero => exact fun eq => Fs.1 (Eq.symm eq)
    | succ k ih =>
      intro w
      obtain ⟨j,path,edgeF⟩ := w.last
      have mem := all j
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with eq|eq|eq|eq|eq|eq|eq <;> subst j
      · exact ih (by omega) path
      · exact rf edgeF
      · exact af ((step edgeF).pad (by decide))
      · exact bf ((step edgeF).pad (by decide))
      · exact bf (((step bc).join (step edgeF)).pad (by decide))
      · exact bf ((step bc).join ((step cd).join (step edgeF)))
      · exact far (path.pad (by omega))
  exact unreachable 5 le_rfl (reach f)

end V13
