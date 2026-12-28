import Escape

open Set
noncomputable section
namespace V13

variable {ι : Type} {v : ι → E}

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
    Walk (hull v) (centroid (hull v)) n (v i) (v j) := by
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
theorem depthFive [Fintype ι] {r : ι} (h : Shape v) (size : Fintype.card ι ≤ 8)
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
  have nine := Finset.card_le_univ ({r,a,d,b,e,c,f,x,y} : Finset ι)
  omega

end V13
