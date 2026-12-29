import Nine
import ThreeLowest

/- The geometry and counting proof from Positions, with only the two projection
levels assumed and all coordinates relative to the proposed reference point. -/
open Set
noncomputable section
namespace V13.Relax
structure Data {ι : Type} (v : ι → E) : Prop where
  inj : Function.Injective v
  two : Cut.pairLimits v 0
structure Rooted {ι : Type} (v : ι → E) (r : ι) : Prop where
  ne : v r ≠ 0
  up : ∀ i, i ≠ r → ∃ j, climb v j i

theorem Data.body {ι : Type} {v : ι → E} (h : Data v) : support v :=
  by
    intro u r
    obtain ⟨j,k,_,order,ineq⟩ := h.two u r
    exact ⟨j,by linarith only [order,ineq]⟩

theorem parents {ι : Type} {v : ι → E} {r : ι} (m : Rooted v r) :
    ∃ p : ι → ι, ∀ i, i ≠ r → climb v (p i) i := by
  classical
  have existsP (i) : ∃ j, i ≠ r → climb v j i := by
    by_cases eq : i = r
    · exact ⟨r,fun ne => (ne eq).elim⟩
    obtain ⟨j,h⟩ := m.up _ eq
    exact ⟨j,fun _ => h⟩
  choose p h using existsP
  exact ⟨p,h⟩

end V13.Relax
end


-- EightShapes
open Set
noncomputable section
namespace V13.Relax.Chart

abbrev Idx := Fin 8
variable {v : Idx → E} {r a b c d e : Idx}

theorem reached (_h : Data v) (m : Rooted v r) (i : Idx) :
    ∃ n, within v r i n := by
  classical
  obtain ⟨p,hp⟩ := parents m
  let D (j) := Finset.univ.filter fun k => ‖V v j‖^2 < ‖V v k‖^2
  have go (j : Idx) (ne : j ≠ r) : edge v (p j) j ∧ (D (p j)).card < (D j).card := by
    have lt := (hp j ne).2
    refine ⟨(hp j ne).1, Finset.card_lt_card ⟨?_,?_⟩⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.trans (Finset.mem_filter.mp hk).2⟩
    · intro rev
      have e := rev (show p j ∈ D j from Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp e).2
  have progress (k : ℕ) (j) (le : (D j).card ≤ k) : ∃ n, within v r j n := by
    induction k generalizing j with
    | zero =>
      by_cases e : j = r
      · subst j; exact ⟨0,rfl⟩
      exact (Nat.not_lt_zero _ ((go j e).2.trans_le le)).elim
    | succ k ih =>
      by_cases e : j = r
      · subst j; exact ⟨0,rfl⟩
      obtain ⟨s,dec⟩ := go j e
      obtain ⟨n,t⟩ := ih _ (Nat.le_of_lt_succ (dec.trans_le le))
      exact ⟨_,t.join (within.one s)⟩
  exact progress _ i le_rfl

theorem exactlyFive (h : Data v) (m : Rooted v r) :
    ∃ i, within v r i 5 ∧ ¬within v r i 4 := by
  classical
  obtain ⟨i,far⟩ := depthFive h.body (by simp) m.ne
  obtain ⟨n,path⟩ := reached h m i
  have ex : ∃ l, ∃ j, within v r j l ∧ ¬within v r j 4 := ⟨n,i,path,far⟩
  have hh := Nat.find_spec ex
  obtain ⟨j,w,fail⟩ := hh
  have gt : 4 < Nat.find ex := lt_of_not_ge (fun le => fail (w.pad le))
  have ub : Nat.find ex ≤ 5 := by
    by_contra! bad
    let k := Nat.find ex - 1
    have eq : Nat.find ex = k+1 := by unfold k; omega
    have path' : within v r j (k+1) := eq ▸ w
    obtain ⟨z,dz,zj⟩ := path'.last
    have skip : ¬within v r z 4 := by
      intro p
      exact fail (by
        have prev : within v r j 5 := p.join (within.one zj)
        have high := Nat.find_min' ex ⟨j,prev,fail⟩
        omega)
    have e := Nat.find_min' ex ⟨z,dz,skip⟩
    omega
  exact ⟨j,w.pad ub,fail⟩

def chain5 (v : Idx → E) (r a b c d e : Idx) :=
  edge v r a ∧ edge v a b ∧ edge v b c ∧ edge v c d ∧ edge v d e

def spine (r a b c d e : Idx) : Finset Idx := {r,a,b,c,d,e}

theorem spineCard (p : chain5 v r a b c d e) (far : ¬within v r e 4) :
    (spine r a b c d e).card = 6 := by
  obtain ⟨ra,ab,bc,cd,de⟩ := p
  have step := @within.one Idx v
  have self := within.self v
  have A := step ra
  have B := A.join (step ab)
  have C := B.join (step bc)
  have D := C.join (step cd)
  have na : ¬within v r a 0 :=
    shortest far (k:=1) rfl ((step ab).join ((step bc).join ((step cd).join (step de)))) (by decide)
  have nb : ¬within v r b 1 :=
    shortest far (k:=2) rfl ((step bc).join ((step cd).join (step de))) (by decide)
  have nc : ¬within v r c 2 :=
    shortest far (k:=3) rfl ((step cd).join (step de)) (by decide)
  have nd : ¬within v r d 3 :=
    shortest far (k:=4) rfl (step de) (by decide)
  unfold spine
  rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨shortestPrefix na (self _),shortestPrefix nb ((self _).pad (by decide)),
      shortestPrefix nc ((self _).pad (by decide)),shortestPrefix nd ((self _).pad (by decide)),
      shortestPrefix far ((self _).pad (by decide))⟩)]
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

/-- Either a six-edge spine and a leaf, or a five-edge spine with a
second arm of length two at its root. The displayed labels are surjective. -/
def patterns (v : Idx → E) (r : Idx) :=
  ∃ l : Idx → Idx, Function.Surjective l ∧ l 0 = r ∧
    chain5 v (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) ∧
    ((edge v (l 5) (l 6) ∧ ∃ k : Fin 7, edge v (l k.castSucc) (l 7)) ∨
     (edge v (l 0) (l 6) ∧ edge v (l 6) (l 7)))

theorem onto {x y : Idx} (cover : ∀ i, i = r ∨ i = a ∨ i = b ∨ i = c ∨
    i = d ∨ i = e ∨ i = x ∨ i = y) :
    Function.Surjective (![r,a,b,c,d,e,x,y] : Idx → Idx) := by
  intro i
  rcases cover i with q|q|q|q|q|q|q|q <;> subst i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩


set_option maxHeartbeats 600000 in
theorem classify (h : Data v) (m : Rooted v r) : patterns v r := by
  obtain ⟨e,five,far⟩ := exactlyFive h m
  obtain ⟨a,ra,b,ab,c,bc,d,cd,i,di,eq⟩ := five
  change i = e at eq
  subst i
  let p : chain5 v r a b c d e := ⟨ra,ab,bc,cd,di⟩
  obtain ⟨x,rx,ax,bx⟩ := escape133 h.body (m.ne) ra ab
  have step := @within.one Idx v
  have outside : x ∉ spine r a b c d e := by
    simp only [spine,Finset.mem_insert,Finset.mem_singleton]
    rintro (eq|eq|eq|eq|eq|eq) <;> subst x
    · exact rx (edge_self v _)
    · exact rx ra
    · exact ax ((step ab).pad (by decide))
    · exact bx ((step bc).pad (by decide))
    · exact bx (((step bc).join (step cd)).pad (by decide))
    · exact bx ((step bc).join ((step cd).join (step di)))
  let U := insert x (spine r a b c d e)
  have seven : U.card = 7 := by
    unfold U; rw [Finset.card_insert_of_notMem outside,spineCard p far]
  have one : (Finset.univ \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),seven]; rfl
  obtain ⟨y,eq⟩ := Finset.card_eq_one.mp one
  have yMiss : y ∉ U := (Finset.mem_sdiff.mp (eq.symm ▸ Finset.mem_singleton_self y)).2
  have cover (j : Idx) : j=r ∨ j=a ∨ j=b ∨ j=c ∨ j=d ∨ j=e ∨ j=x ∨ j=y := by
    by_cases mem : j ∈ U
    · simp only [U,spine,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with z|z|z|z|z|z|z
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl z))))))
      · exact .inl z
      · exact .inr (.inl z)
      · exact .inr (.inr (.inl z))
      · exact .inr (.inr (.inr (.inl z)))
      · exact .inr (.inr (.inr (.inr (.inl z))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl z)))))
    have t : j ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,mem⟩
    rw [eq,Finset.mem_singleton] at t
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (t)))))))
  have nx : x ≠ r := fun e => rx (by rw [e];exact edge_self v _)
  have ny : y ≠ r := by intro e; apply yMiss; simp [U,spine,e]
  obtain ⟨par,hp⟩ := parents m
  have parent (i) (ne : i ≠ r) : climb v (par i) i := hp i ne
  have nePar (i) (ne : i ≠ r) : par i ≠ i := by
    intro eq; have vlt := (hp i ne).2; rw [eq] at vlt; exact lt_irrefl _ vlt
  have X := parent x nx
  have Y := parent y ny
  have two : par x = e ∨ par x = y := by
    have q := X.1
    rcases cover (par x) with z|z|z|z|z|z|z|z <;> rw [z] at q
    · exact (rx q).elim
    · exact (ax ((step q).pad (by decide))).elim
    · exact (bx ((step q).pad (by decide))).elim
    · exact (bx (((step bc).join (step q)).pad (by decide))).elim
    · exact (bx ((step bc).join ((step cd).join (step q)))).elim
    · exact .inl z
    · exact (nePar x nx z).elim
    · exact .inr z
  rcases two with ex|yx
  · refine ⟨![r,a,b,c,d,e,x,y],onto cover,rfl,p,.inl ⟨?_,?_⟩⟩
    · change edge v e x; exact ex ▸ X.1
    have q := Y.1
    rcases cover (par y) with z|z|z|z|z|z|z|z <;> rw [z] at q
    · exact ⟨0,q⟩
    · exact ⟨1,q⟩
    · exact ⟨2,q⟩
    · exact ⟨3,q⟩
    · exact ⟨4,q⟩
    · exact ⟨5,q⟩
    · exact ⟨6,q⟩
    · exact (nePar y ny z).elim
  have yxE : edge v y x := yx ▸ X.1
  have q := Y.1
  rcases cover (par y) with z|z|z|z|z|z|z|z <;> rw [z] at q
  · exact ⟨![r,a,b,c,d,e,y,x],onto (fun i => by simpa only [or_assoc,or_left_comm,or_comm] using cover i),rfl,p,.inr ⟨q,yxE⟩⟩
  · exact (ax (((step q).join (step yxE)).pad (by decide))).elim
  · exact (bx (((step q).join (step yxE)).pad (by decide))).elim
  · exact (bx ((step bc).join ((step q).join (step yxE)))).elim
  · exact ⟨![r,a,b,c,d,y,x,e],onto (fun i => by simpa only [or_assoc,or_left_comm,or_comm] using cover i),rfl,
      ⟨ra,ab,bc,cd,q⟩,.inl ⟨yxE,⟨4,di⟩⟩⟩
  · exact ⟨![r,a,b,c,d,e,y,x],onto (fun i => by simpa only [or_assoc,or_left_comm,or_comm] using cover i),rfl,p,
      .inl ⟨q,⟨6,yxE⟩⟩⟩
  · have xlt := X.2
    have ylt := Y.2
    rw [yx] at xlt
    rw [z] at ylt
    exact (xlt.not_ge ylt.le).elim
  · exact (nePar y ny z).elim

end V13.Relax.Chart
end

-- TwoStep
noncomputable section
namespace V13.Relax
namespace TwoStep

theorem rootBound : Bound 2 (9/16) (3/4) (3/8) := by
  have h1 : Bound 1 (1/2) (1/2) (1/8) :=
    transfer 2 (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (9/16) (3/4) (3/8) :=
    transfer (3/4) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h2

theorem middleBound : Bound 2 (3/4) (1/2) (1/6) := by
  have h1 : Bound 1 (3/4) (1/2) (1/12) :=
    transfer 3 (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (3/4) (1/2) (1/6) :=
    transfer (3/2) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h2

theorem lastBound : Bound 3 (27/32) (3/8) (1/6) := by
  have h1 : Bound 1 (3/4) (1/2) (1/12) :=
    transfer 3 (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (27/32) (3/8) (1/8) :=
    transfer (9/4) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (27/32) (3/8) (1/6) :=
    transfer (27/16) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h3

def F (R B : E) := 9/16*‖R‖^2-3/4*inner ℝ (R+B) R+3/8*‖R+B‖^2
def G (R B : E) := 3/4*‖B‖^2-1/2*inner ℝ (R+B) B+1/6*‖R+B‖^2
def T (R B : E) := 27/32*‖B‖^2-3/8*inner ℝ (R+B) B+1/6*‖R+B‖^2

theorem gaps {R A B : E} (ra : canStep R A) (ab : canStep A B) (nr : 0 < ‖R‖^2) :
    3*F R B < inner ℝ (R+B) R ∧
    T R B+2*F R B < inner ℝ (R+B) R ∧
    T R B+2*G R B < inner ℝ (R+B) R := by
  have q := quad A (R+(6/5:ℝ) • B) 1
  have p := quad A (R+(3/2:ℝ) • B) 1
  simp only [inner_add_left,real_inner_smul_left,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm A B] at p q
  unfold canStep at ra ab
  simp only [F,G,T,inner_add_left,real_inner_self_eq_norm_sq,norm_add_sq_real,real_inner_comm R B]
  constructor
  · linarith only [q,ra,ab,nr,sq_nonneg ‖B‖]
  constructor
  · linarith only [q,ra,ab,nr,sq_nonneg ‖B‖]
  · linarith only [p,ra,ab,nr,sq_nonneg ‖B‖]

variable {ι : Type} {v : ι → E} {r a b : ι}

theorem obstructionWithOutside (h : Data v) (nr : v r ≠ (0:E)) (ra : edge v r a)
    (ab : edge v a b) (y : ι) (tip : within v b y 3)
    (rest : ∀ i, i ≠ y → within v r i 2 ∨ within v b i 2 ∨
      -inner ℝ (V v r + V v b) (V v i) ≤ F (V v r) (V v b)) : False := by
  let R := V v r
  let B := V v b
  let u := R+B
  let D (i) := -inner ℝ u (V v i)
  have pos : 0 < ‖R‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr nr)
  obtain ⟨f,t1,t2⟩ := gaps ra ab pos
  have short (i) (ne : i ≠ y) : D i ≤ F R B ∨ D i ≤ G R B := by
    rcases rest i ne with s|s|s
    · exact Or.inl (rootBound s.walk u)
    · exact Or.inr (middleBound s.walk u)
    · exact Or.inl s
  have long (i) : D i ≤ F R B ∨ D i ≤ T R B := by
    by_cases e : i=y
    · subst i; exact Or.inr (lastBound tip.walk u)
    rcases rest i e with s|s|s
    · exact Or.inl (rootBound s.walk u)
    · exact Or.inr (lastBound (s.pad (m:=3) (by decide)).walk u)
    · exact Or.inl s
  have gap1 : 3*F R B < inner ℝ u R := f
  have gap2 : T R B+2*F R B < inner ℝ u R := t1
  have gap3 : T R B+2*G R B < inner ℝ u R := t2
  obtain ⟨j,k,ne,ord,hh⟩ := h.two u r
  have cmp : D k ≤ D j := neg_le_neg ord
  have need : inner ℝ u R ≤ D j+2*D k := by
    change inner ℝ u R + inner ℝ u (V v j) + 2*inner ℝ u (V v k) ≤ 0 at hh
    unfold D; linarith only [hh]
  have small : D k ≤ F R B ∨ D k ≤ G R B := by
    by_cases e : k=y
    · exact (short j (fun t => ne (t.trans e.symm))).imp (cmp.trans ·) (cmp.trans ·)
    exact short k e
  rcases long j with q|q
  · linarith only [q,cmp,need,gap1]
  rcases small with p|p
  · linarith only [q,p,need,gap2]
  · linarith only [q,p,need,gap3]

theorem obstruction (h : Data v) (nr : v r ≠ (0:E)) (ra : edge v r a)
    (ab : edge v a b) (y : ι) (tip : within v b y 3)
    (rest : ∀ i, i ≠ y → within v r i 2 ∨ within v b i 2) : False :=
  obstructionWithOutside h nr ra ab y tip (fun i ne =>
    (rest i ne).imp_right Or.inl)

end TwoStep
end V13.Relax
end

-- EightReduction
open Set
noncomputable section
namespace V13.Relax.Chart

/-- In every candidate with eight vertices a weak spanning path through
seven different vertices can start at the root. The last vertex has a
parent at one of the seven positions. -/
def sixAndLeaf (v : Idx → E) (r : Idx) :=
  ∃ l : Idx → Idx, Function.Surjective l ∧ l 0 = r ∧
    chain5 v (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) ∧
    edge v (l 5) (l 6) ∧ ∃ k : Fin 7, edge v (l k.castSucc) (l 7)

theorem sevenShapes {v : Idx → E} {r : Idx} (h : Data v) (m : Rooted v r) :
    sixAndLeaf v r := by
  obtain ⟨l,sur,root,path,extra⟩ := classify h m
  rcases extra with main|⟨u,w⟩
  · exact ⟨l,sur,root,path,main⟩
  obtain ⟨ra,ab,bc,cd,de⟩ := path
  have nr : v (l 0) ≠ (0:E) := by rw [root]; exact m.ne
  have step := @within.one Idx v
  have self := within.self v
  exfalso
  apply TwoStep.obstruction h nr ra ab (l 5) ((step bc).join ((step cd).join (step de)))
  intro i ne
  obtain ⟨j,rfl⟩ := sur i
  fin_cases j
  · exact .inl ((self (l 0)).pad (by decide))
  · exact .inl ((step ra).pad (by decide))
  · exact .inr ((self (l 2)).pad (by decide))
  · exact .inr ((step bc).pad (by decide))
  · exact .inr ((step bc).join (step cd))
  · exact (ne rfl).elim
  · exact .inl ((step u).pad (by decide))
  · exact .inl ((step u).join (step w))

end V13.Relax.Chart
end

-- Predecessor
noncomputable section
namespace V13.Relax.TwoStep

theorem fiveCap : Bound 5 (2375/2268) (25/56) (95/448) := by
  have h1 : Bound 1 (4/5) (1/2) (5/64) :=
    transfer (16/5) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (20/21) (5/14) (25/224) :=
    transfer (8/3) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (35/36) (5/16) (35/256) :=
    transfer (20/9) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (500/513) (25/76) (25/152) :=
    transfer (50/27) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (2375/2268) (25/56) (95/448) :=
    transfer (125/81) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h5

theorem firstGap {P R : E} (p : canStep P R) (pos : 0 < ‖P‖^2)
    (small : 50*‖R‖^2 ≤ 13*‖P‖^2) :
    2375/2268*‖R‖^2 - 25/56*inner ℝ (P+R) R + 95/448*‖P+R‖^2 <
      inner ℝ (P+R) P / 3 := by
  unfold canStep at p
  simp only [inner_add_left,real_inner_self_eq_norm_sq,norm_add_sq_real,real_inner_comm P R]
  linarith only [p,pos,small]

variable {ι : Type} {v : ι → E} {p r a b : ι}

theorem firstRadius (h : Data v) (np : v p ≠ (0:E)) (pr : edge v p r)
    (all : ∀ i, i = p ∨ within v r i 5) :
    13*‖V v p‖^2 < 50*‖V v r‖^2 := by
  have pos : 0 < ‖V v p‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr np)
  by_contra! small
  obtain ⟨i,lo⟩ := h.body (V v p+V v r) p
  change inner ℝ (V v p+V v r) (V v p) ≤ -3*inner ℝ (V v p+V v r) (V v i) at lo
  rcases all i with e|s
  · subst i
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (V v p) (V v r)] at lo
    change ‖V v r‖^2 ≤ inner ℝ (V v p) (V v r) at pr
    linarith only [pos,lo,pr,sq_nonneg ‖V v r‖]
  · have l := lt_of_le_of_lt (fiveCap s.walk (V v p+V v r)) (firstGap pr pos small)
    unfold V at lo l
    linarith only [lo,l]

theorem predecessorBound (pr : edge v p r) (ra : edge v r a) (ab : edge v a b)
    (big : 13*‖V v p‖^2 < 50*‖V v r‖^2) :
    -inner ℝ (V v r+V v b) (V v p) ≤ F (V v r) (V v b) := by
  have path := (within.one pr).join ((within.one ra).join (within.one ab))
  have q := direct3 path.walk (V v p)
  change -inner ℝ (V v p) (V v b) ≤
    21/40*‖V v p‖^2 - 3/4*inner ℝ (V v p) (V v p) + 21/40*‖V v p‖^2 at q
  rw [real_inner_self_eq_norm_sq] at q
  change ‖V v r‖^2 ≤ inner ℝ (V v p) (V v r) at pr
  simp only [F,inner_add_left,real_inner_self_eq_norm_sq,norm_add_sq_real,
    real_inner_comm (V v p) (V v r),real_inner_comm (V v p) (V v b),real_inner_comm (V v r) (V v b)]
  linarith only [q,pr,big,sq_nonneg ‖V v b‖,sq_nonneg ‖V v r‖]

theorem withPredecessor (h : Data v)
    (np : v p ≠ (0:E)) (pr : edge v p r) (ra : edge v r a) (ab : edge v a b)
    (y : ι) (tip : within v b y 3)
    (rest : ∀ i, i ≠ y → i = p ∨ within v r i 2 ∨ within v b i 2) : False := by
  have all (i) : i = p ∨ within v r i 5 := by
    have rb := (within.one ra).join (within.one ab)
    by_cases eq : i = y
    · subst i; exact .inr (rb.join tip)
    rcases rest i eq with e | s | s
    · exact .inl e
    · exact .inr (s.pad (by decide))
    · exact .inr ((rb.join s).pad (by decide))
  have big := firstRadius h np pr all
  have nr : v r ≠ (0:E) := by
    intro eq
    have zero : V v r = 0 := sub_eq_zero.mpr eq
    rw [zero,norm_zero] at big
    linarith only [big,sq_nonneg ‖V v p‖]
  apply obstructionWithOutside h nr ra ab y tip
  intro i ne
  rcases rest i ne with e|s|s
  · subst i; exact .inr (.inr (predecessorBound pr ra ab big))
  · exact .inl s
  · exact .inr (.inl s)

end V13.Relax.TwoStep
end

-- ThreeBranches
noncomputable section
namespace V13.Relax.Chart

def remaining (v : Idx → E) (r : Idx) :=
  ∃ l : Idx → Idx, Function.Surjective l ∧ l 0 = r ∧
    chain5 v (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) ∧ edge v (l 5) (l 6) ∧
    (edge v (l 0) (l 7) ∨ edge v (l 5) (l 7) ∨ edge v (l 6) (l 7))

theorem three {v : Idx → E} {r : Idx} (h : Data v)
    (m : Rooted v r) : remaining v r := by
  obtain ⟨l,onto,root,p,ef,k,extra⟩ := sevenShapes h m
  refine ⟨l,onto,root,p,ef,?_⟩
  obtain ⟨ra,ab,bc,cd,de⟩ := p
  by_contra! miss
  obtain ⟨no0,no5,no6⟩ := miss
  have step := @within.one Idx v
  have nr : v (l 0) ≠ (0:E) := by rw [root]; exact m.ne
  have last : within v (l 1) (l 7) 2 ∨ within v (l 3) (l 7) 2 := by
    fin_cases k
    · exact (no0 extra).elim
    · exact .inl ((step extra).pad (by decide))
    · exact .inl ((step ab).join (step extra))
    · exact .inr ((step extra).pad (by decide))
    · exact .inr ((step cd).join (step extra))
    · exact (no5 extra).elim
    · exact (no6 extra).elim
  apply TwoStep.withPredecessor h nr ra ab bc (l 6) ((step cd).join ((step de).join (step ef)))
  intro i ne
  obtain ⟨j,rfl⟩ := onto i
  fin_cases j
  · exact .inl rfl
  · exact .inr (.inl ((within.self v (l 1)).pad (by decide)))
  · exact .inr (.inl ((step ab).pad (by decide)))
  · exact .inr (.inl ((step ab).join (step bc)))
  · exact .inr (.inr ((step cd).pad (by decide)))
  · exact .inr (.inr ((step cd).join (step de)))
  · exact (ne rfl).elim
  · exact .inr last

end V13.Relax.Chart
end
