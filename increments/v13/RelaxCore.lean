import Eight

/- This variant extracts the arguments in Escape, Deep, Fork, Long and
Eight which use only radial steps and the opposite-projection inequality.
The vectors are relative to the chosen reference point. -/
open Set
noncomputable section
namespace V13.Relax

def support {ι : Type} (v : ι → E) :=
  ∀ (u : E) (r : ι), ∃ i, inner ℝ u (v r-0) ≤ -3 * inner ℝ u (v i-0)

variable {ι : Type} {v : ι → E}
def V (v : ι → E) (i : ι) := v i - 0
def edge (v : ι → E) (i j : ι) := canStep (V v i) (V v j)
def climb (v : ι → E) (i j : ι) := edge v i j ∧ ‖V v j‖^2 < ‖V v i‖^2
theorem edge_self (v : ι → E) (i : ι) : edge v i i := by simp [edge,canStep]

theorem escape (h : support v) {a b : ι}
    (ne : v a ≠ (0:E)) (edge : edge v a b) :
    ∃ i, ¬Walk (hull v) ((0:E)) 3 (v a) (v i) ∧
         ¬Walk (hull v) ((0:E)) 3 (v b) (v i) := by
  let u := tilt (V v a) (V v b)
  have pos : 0 < ‖V v a‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr ne)
  obtain ⟨j,low⟩ := h u a
  obtain ⟨gap1,gap2⟩ := tiltGap edge pos
  change inner ℝ u (V v a) ≤ -3*inner ℝ u (V v j) at low
  unfold u at low; unfold V at gap1 gap2 low
  refine ⟨j,fun p => ?_,fun p => ?_⟩
  · have key := lt_of_le_of_lt (direct3 p _) gap1
    linarith only [low,key]
  · have key := lt_of_le_of_lt (shift3 p _) gap2
    linarith only [low,key]

/-- Height measured in the graph of all weak steps between actual vertices. -/
def within (v : ι → E) (r i : ι) (n : ℕ) : Prop :=
  match n with
  | 0 => r = i
  | m+1 => ∃ j, edge v r j ∧ within v j i m

theorem within.pad {i j : ι} {n m : ℕ} (w : within v i j n) (le : n ≤ m) :
    within v i j m := by
  induction m,le using Nat.le_induction with
  | base => exact w
  | succ m _ ih => exact ⟨i,edge_self v i,ih⟩

theorem within.walk {i j : ι} {n : ℕ} (w : within v i j n) :
    Walk (hull v) ((0:E)) n (v i) (v j) := by
  have mem (k) : v k ∈ hull v := subset_convexHull ℝ _ (mem_range_self k)
  induction n generalizing i with
  | zero => change i = j at w; subst i; exact .nil (mem _)
  | succ m ih =>
    obtain ⟨k,e,t⟩ := w
    exact .cons (mem _) e (ih t)

theorem within.join {i j k : ι} {n m : ℕ} (p : within v i j n) (q : within v j k m) :
    within v i k (n+m) := by
  induction n generalizing i with
  | zero => change i=j at p; subst i; simpa
  | succ n ih =>
    obtain ⟨a,w,p⟩ := p
    rw [Nat.succ_add]
    exact ⟨a,w,ih p⟩

/-- The two far vertices require disjoint chains of four new labels. -/
theorem depthFive [Fintype ι] {r : ι} (h : support v) (size : Fintype.card ι ≤ 8)
    (m : v r ≠ 0) : ∃ i, ¬within v r i 4 := by
  classical
  by_contra! reach
  have nr := m
  obtain ⟨x,far,_⟩ := escape h nr (edge_self v r)
  obtain ⟨a,ra,b,ab,c,bc,t,cx,e⟩ := reach x
  change t = x at e
  subst t
  obtain ⟨y,fy,ay⟩ := escape h nr ra
  obtain ⟨d,rd,e,de,f,ef,t,fy',et⟩ := reach y
  change t = y at et
  subst t
  have avoid (i) (n : ℕ) (j : ℕ) (sum : n+j=4) (_left : within v r i n)
      (right : within v i y j) (lt : 0 < n) :
      (¬within v r i (n-1)) ∧ (¬within v a i (n-1)) := by
    have w : n-1+j=3 := by omega
    constructor
    · intro skip
      have z := skip.join right; rw [w] at z; exact fy z.walk
    · intro skip
      have z := skip.join right; rw [w] at z; exact ay z.walk
  have avoidX (i) (n : ℕ) (j : ℕ) (sum : n+j=4)
      (right : within v i x j) (lt : 0 < n) : ¬within v r i (n-1) := by
    intro skip
    have z := skip.join right
    rw [show n-1+j=3 by omega] at z
    exact far z.walk
  have self (i) : within v i i 0 := rfl
  have unit {i j} (e : edge v i j) : within v i j 1 := ⟨_,e,rfl⟩
  have xa := unit ra
  have xb := xa.join (unit ab)
  have xc := xb.join (unit bc)
  have xx := xc.join (unit cx)
  have yd := unit rd
  have ye := yd.join (unit de)
  have yf := ye.join (unit ef)
  have yy := yf.join (unit fy')
  let rank (i : ι) := Nat.find (show ∃ n, within v r i n from ⟨4,reach i⟩)
  have value (i : ι) (n : ℕ) (atN : within v r i n)
      (low : ¬within v r i (n-1)) : rank i = n := by
    let ex : ∃ n, within v r i n := ⟨4,reach i⟩
    have le := Nat.find_min' ex atN
    have hh := Nat.find_spec ex
    change rank i ≤ n at le
    change within v r i (rank i) at hh
    exact le.antisymm (le_of_not_gt fun lt => low (hh.pad (by omega)))
  have h0 : rank r = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (self _))
  have a0 := avoidX a 1 3 rfl ((unit ab).join ((unit bc).join (unit cx))) (by decide)
  have b0 := avoidX b 2 2 rfl ((unit bc).join (unit cx)) (by decide)
  have c0 := avoidX c 3 1 rfl (unit cx) (by decide)
  have x0 := avoidX x 4 0 rfl (self _) (by decide)
  have dd := avoid d 1 3 rfl yd ((unit de).join ((unit ef).join (unit fy'))) (by decide)
  have ee := avoid e 2 2 rfl ye ((unit ef).join (unit fy')) (by decide)
  have ff := avoid f 3 1 rfl yf (unit fy') (by decide)
  have gg := avoid y 4 0 rfl yy (self _) (by decide)
  have ha := value a 1 xa a0
  have hb := value b 2 xb b0
  have hc := value c 3 xc c0
  have hx := value x 4 xx x0
  have hd := value d 1 yd dd.1
  have he := value e 2 ye ee.1
  have hf := value f 3 yf ff.1
  have hy := value y 4 yy gg.1
  have ad : a ≠ d := fun eq => dd.2 (show within v a d 0 from eq)
  have be : b ≠ e := by rintro rfl; exact ee.2 (unit ab)
  have cf : c ≠ f := by rintro rfl; exact ff.2 ((unit ab).join (unit bc))
  have xy : x ≠ y := by rintro rfl; exact gg.2 ((unit ab).join ((unit bc).join (unit cx)))
  have card : ({r,a,d,b,e,c,f,x,y} : Finset ι).card = 9 := by
    have sep {i j : ι} {m n : ℕ} (hi : rank i = m) (hj : rank j = n) (ne : m ≠ n) : i ≠ j :=
      fun eq => ne (hi.symm.trans ((congrArg rank eq).trans hj))
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨sep h0 ha (by decide), sep h0 hd (by decide), sep h0 hb (by decide), sep h0 he (by decide), sep h0 hc (by decide), sep h0 hf (by decide), sep h0 hx (by decide), sep h0 hy (by decide)⟩)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨ad, sep ha hb (by decide), sep ha he (by decide), sep ha hc (by decide), sep ha hf (by decide), sep ha hx (by decide), sep ha hy (by decide)⟩)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨sep hd hb (by decide), sep hd he (by decide), sep hd hc (by decide), sep hd hf (by decide), sep hd hx (by decide), sep hd hy (by decide)⟩)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨be, sep hb hc (by decide), sep hb hf (by decide), sep hb hx (by decide), sep hb hy (by decide)⟩)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨sep he hc (by decide), sep he hf (by decide), sep he hx (by decide), sep he hy (by decide)⟩)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨cf, sep hc hx (by decide), sep hc hy (by decide)⟩)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨sep hf hx (by decide), sep hf hy (by decide)⟩)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact xy)]
    rfl
  have nine := Finset.card_le_univ ({r,a,d,b,e,c,f,x,y} : Finset ι)
  omega

theorem escape133 (h : support v)
    {r a b : ι} (nr : v r ≠ (0:E)) (ra : edge v r a) (ab : edge v a b) :
    ∃ i, ¬edge v r i ∧ ¬within v a i 3 ∧ ¬within v b i 3 := by
  have pos : 0 < ‖V v r‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr nr)
  rcases le_total (25 * ‖V v a‖^2) (11 * ‖V v r‖^2) with small|big
  · let u := V v r + (2:ℝ) • V v a
    obtain ⟨i,low⟩ := h u r
    change inner ℝ u (V v r) ≤ -3 * inner ℝ u (V v i) at low
    have fail (p : within v a i 4) : False := by
      have cut := smallTilt ra pos small
      have endpt := capFour p.walk u
      change -inner ℝ u (V v i) ≤ 18750/9947 * ‖V v a‖^2 -
        25/29 * inner ℝ u (V v a) + 6/29 * ‖u‖^2 at endpt
      unfold u at endpt low
      linarith only [endpt,low,cut]
    exact ⟨i,fun s => (directTilt ra pos s).not_ge low,
      fun p => fail (p.pad (by decide)),fun p => fail ⟨b,ab,p⟩⟩
  · let u := tilt (V v a) (V v b)
    obtain ⟨i,low⟩ := h u a
    change inner ℝ u (V v a) ≤ -3 * inner ℝ u (V v i) at low
    obtain ⟨p,q⟩ := tiltGap ab (by linarith only [big,pos])
    refine ⟨i,fun s => (bigTilt ra ab pos big s).not_ge low,?_,?_⟩
    · intro path
      have key := lt_of_le_of_lt (direct3 path.walk u) p
      change -inner ℝ u (V v i) < inner ℝ u (V v a) / 3 at key
      linarith only [low,key]
    · intro path
      have key := lt_of_le_of_lt (shift3 path.walk u) q
      change -inner ℝ u (V v i) < inner ℝ u (V v a) / 3 at key
      linarith only [low,key]

variable {r x : ι} {n : ℕ}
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
theorem depthSix [Fintype ι] (h : support v) (size : Fintype.card ι ≤ 7)
    (m : v r ≠ 0) : ∃ i, ¬within v r i 5 := by
  classical
  by_contra! reach
  obtain ⟨x,far⟩ := depthFive h (by omega) m
  obtain ⟨a,ra,b,ab,c,bc,d,cd,t,dx,e⟩ := reach x
  change t = x at e; subst t
  obtain ⟨f,rf,af,bf⟩ := escape133 h m ra ab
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


theorem full [Fintype ι] (h : support v) (size : Fintype.card ι ≤ 7) (nr : v r ≠ 0)
    (parents : ∀ i, i ≠ r → ∃ j, climb v j i) :
    ∃ l : Fin 7 → ι, Function.Surjective l ∧
      ∀ i : Fin 6, climb v (l i.castSucc) (l i.succ) := by
  obtain ⟨z,miss⟩ := depthSix h size nr
  have up {i : ι} {n} (path : within v i z n) (le : n ≤ 5) :
      ∃ j, climb v j i ∧ within v j z (n+1) := by
    have ne : i ≠ r := by rintro rfl; exact miss (path.pad le)
    obtain ⟨j,c⟩ := parents i ne
    exact ⟨j,c,⟨i,c.1,path⟩⟩
  obtain ⟨f,fz,pf⟩ := up (within.self v z) (by decide)
  obtain ⟨e,ef,pe⟩ := up pf (by decide)
  obtain ⟨d,de,pd⟩ := up pe (by decide)
  obtain ⟨c,cd,pc⟩ := up pd (by decide)
  obtain ⟨b,bc,pb⟩ := up pc (by decide)
  obtain ⟨a,ab,_⟩ := up pb (by decide)
  let l : Fin 7 → ι := ![a,b,c,d,e,f,z]
  have chain : ∀ i : Fin 6, climb v (l i.castSucc) (l i.succ) := by
    intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fz
  have strict : StrictAnti (fun i => ‖V v (l i)‖^2) :=
    Fin.strictAnti_iff_succ_lt.mpr (fun i => (chain i).2)

  have inj : Function.Injective l := fun _ _ e =>
    strict.injective (congrArg (fun j => ‖V v j‖^2) e)
  have le := Fintype.card_le_of_injective _ inj
  have eq : Fintype.card (Fin 7) = Fintype.card ι := le.antisymm (by simpa using size)
  exact ⟨l,((Fintype.bijective_iff_injective_and_card l).mpr ⟨inj,eq⟩).2,chain⟩

open Gram in
theorem necessary [Fintype ι] (h : support v) (nr : v r ≠ 0)
    (parents : ∀ i, i ≠ r → ∃ j, climb v j i) : 8 ≤ Fintype.card ι := by
  by_contra! small
  obtain ⟨l,onto,path⟩ := full h (by omega) nr parents
  let X := fun i => V v (l i)
  have n0 : X 0 ≠ 0 := by
    have lt : 0 < ‖X 0‖^2 := (sq_nonneg _).trans_lt (path 0).2
    intro eq
    simp [eq] at lt
  have ok (i : Fin 6) : signed X (one i.succ,one i.succ-one i.castSucc) := by
    simp only [signed,lin_one,lin_sub,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm,sub_nonpos]
    exact (path i).1
  have all : ∀ t ∈ chain7, signed X t := by
    simp only [chain7,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨ok 0,ok 1,ok 2,ok 3,ok 4,ok 5⟩
  have far (a : Row 7) (i : Fin 7) : ∃ j, signed X (farTerm a i j) := by
    obtain ⟨k,lo⟩ := h (lin X a) (l i)
    obtain ⟨j,rfl⟩ := onto k
    change inner ℝ (lin X a) (X i) ≤ -3 * inner ℝ (lin X a) (X j) at lo
    refine ⟨j,?_⟩
    simp only [signed,farTerm,lin_add,lin_one,inner_add_right]
    linarith only [lo]
  exact impossible n0 all (far _ _) (far _ _)

end V13.Relax
