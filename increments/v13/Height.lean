import ThreeLowest

open Set
noncomputable section
namespace V13

theorem backwardThree : Bound 3 (363/400) (11/8) (3/4) := by
  have h1 : Bound 1 (1/2) (1/2) (1/8) :=
    transfer 2 (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (121/240) (11/24) (11/48) :=
    transfer (11/10) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (363/400) (11/8) (3/4) :=
    transfer (121/200) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h3

theorem backwardFour : Bound 4 (20/9) 4 (32/15) := by
  have h1 : Bound 1 (15/32) (1/2) (2/15) :=
    transfer (15/8) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (1/2) (2/5) (16/75) :=
    transfer (5/4) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (25/48) (1/2) (1/3) :=
    transfer (5/6) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (20/9) 4 (32/15) :=
    transfer (5/9) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h4

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι}

theorem threeTips (h : Shape v) (size : 3 ≤ Fintype.card ι)
    (nr : v r ≠ centroid (hull v)) (reach : ∀ i, within v r i 4) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ¬within v r i 3 ∧ ¬within v r j 3 ∧ ¬within v r k 3 := by
  let R := V v r
  have pos : 0 < ‖R‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr nr)
  obtain ⟨i,j,k,d,e,f,ab,bc,low⟩ := Weight.tripleNecessary h.body size R r
  have B (x) : -inner ℝ R (V v x) ≤ 16/45 * ‖R‖^2 := by
    have a := backwardFour (reach x).walk R
    change -inner ℝ R (V v x) ≤ 20/9*‖R‖^2-4*inner ℝ R R+32/15*‖R‖^2 at a
    rw [real_inner_self_eq_norm_sq] at a
    linarith only [a]
  have fail (x) (le : inner ℝ R (V v x) ≤ inner ℝ R (V v k)) : ¬within v r x 3 := by
    intro w
    have a := backwardThree w.walk R
    change -inner ℝ R (V v x) ≤ 363/400*‖R‖^2-11/8*inner ℝ R R+3/4*‖R‖^2 at a
    change inner ℝ R R + inner ℝ R (V v i) + inner ℝ R (V v j) + inner ℝ R (V v k) ≤ 0 at low
    rw [real_inner_self_eq_norm_sq] at a low
    linarith only [pos,B i,B j,low,le,a]
  exact ⟨i,j,k,d,e,f,fail _ (ab.trans bc),fail _ bc,fail _ le_rfl⟩

theorem nineDepth (h : Shape v) (size : Fintype.card ι ≤ 9)
    (m : monoAt (hull v) (v r)) : ∃ i, ¬within v r i 4 := by
  classical
  by_contra! reach
  have nr := rootNe h.body m
  obtain ⟨x,far,_⟩ := escape h.body nr (edge_self v r)
  obtain ⟨a,ra,b,ab,c,bc,t,cx,e⟩ := reach x
  change t = x at e
  subst t
  obtain ⟨y,fy,ay⟩ := escape h.body nr ra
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
  have n := Finset.card_le_univ ({r,a,d,b,e,c,f,x,y} : Finset ι)
  have all : ({r,a,d,b,e,c,f,x,y} : Finset ι) = Finset.univ :=
    Finset.eq_univ_of_card _ (by omega)
  have tips (i : ι) (far : ¬within v r i 3) : i = x ∨ i = y := by
    have mem : i ∈ ({r,a,d,b,e,c,f,x,y} : Finset ι) := by rw [all]; exact Finset.mem_univ _
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst i
    · exact (far ((self r).pad (by decide))).elim
    · exact (far (xa.pad (by decide))).elim
    · exact (far (yd.pad (by decide))).elim
    · exact (far (xb.pad (by decide))).elim
    · exact (far (ye.pad (by decide))).elim
    · exact (far xc).elim
    · exact (far yf).elim
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨i,j,k,d1,d2,d3,fi,fj,fk⟩ := threeTips h (by omega) nr reach
  have a1 := tips i fi
  have a2 := tips j fj
  have a3 := tips k fk
  clear * - a1 a2 a3 d1 d2 d3
  grind

end V13
