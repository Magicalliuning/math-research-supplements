import ShiftBounds

/-! The second witness may have more than three entries. -/
namespace Savings.Shift
variable {s b g y : ℕ} {B T : Bag}

lemma max_second (pb : 1 ≤ b) (hs : 20*b ≤ s) {i : ℕ} (sm : i < s) :
    fee s b true i ≤ 3*s-b := by
  by_cases lo : i<cut s b
  · rw [low lo,if_pos rfl,raw];unfold cut at lo;omega
  rw [fee,if_neg (by omega),if_neg lo,if_pos rfl];omega

lemma tail_limit (pb : 1 ≤ b) (hs : 20*b ≤ s)
    (pg : cut s b ≤ g) (gs : g<s) (py : 1 ≤ y) (ty : y<cut s b)
    (lo : ∀ i ∈ T, y ≤ i) (small : ∀ i ∈ T, i < cut s b)
    (many : 2 ≤ T.card) (tight : g+T.sum<s) :
    charge (fee s b true) (g ::ₘ y ::ₘ T) ≤ 6*s-2*b := by
  have c := card_cost lo
  have ex : 2*y+T.card ≤ T.sum+2 := by
    have p := congrArg (fun z => z*T.card) (show y-1+1=y by omega)
    change (y-1+1)*T.card=y*T.card at p
    rw [Nat.add_mul,one_mul] at p
    have := Nat.mul_le_mul_left (y-1) many
    omega
  have e : charge (fee s b true) T = charge raw T := by
    apply price_eq;intro i hi
    rw [low (small i hi)];simp
  rw [charge_cons,charge_cons,e,raw_total,low ty,if_pos rfl,
    fee,if_neg (by omega),if_neg (by omega),if_pos rfl,raw]
  unfold cut at pg;omega

lemma second (pb : 1 ≤ b) (hs : 20*b ≤ s) (pos : Pos B) (tight : Tight s B)
    (cap : weight B+b ≤ 2*s) (big : 6*s-2*b < charge (fee s b true) B) :
    ∃ g x y : ℕ, ∃ Z : Bag, B = g ::ₘ x ::ₘ y ::ₘ Z ∧
      1 ≤ y ∧ y ≤ x ∧ cut s b ≤ g ∧ g+x < s ∧ x+y < s ∧
      3*s < 8*x+b+4 ∧ (Z = 0 ∨ (cut s b ≤ x ∧ Z.sum ≤ 2*b ∧ y ≤ 2*b)) := by
  have two : 2 ≤ B.card := by
    by_contra! tiny
    induction B using Multiset.induction_on with
    | empty => simp at big
    | cons a B _ =>
      rw [Multiset.card_cons] at tiny
      have z := Multiset.card_eq_zero.mp (show B.card=0 by omega)
      rw [charge_cons,z,map_zero] at big
      by_cases sm : a < s
      · have := max_second pb hs sm;omega
      · rw [fee,if_pos (by omega)] at big;omega
  have sm := other_small tight two pos
  have three : 3 ≤ B.card := by
    by_contra! h
    obtain ⟨i,R,e,_⟩ := min_item (B:=B) (by omega)
    rw [e,Multiset.card_cons] at h two
    obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
    have h₁ := max_second pb hs (sm i (by rw [e];simp))
    have h₂ := max_second pb hs (sm j (by rw [e];simp))
    have eq : B = i ::ₘ j ::ₘ 0 := e
    rw [eq,charge_cons,charge_cons,map_zero] at big;omega
  have ex : ∃ g ∈ B, cut s b ≤ g := by
    by_contra! h
    have lp : charge (fee s b true) B ≤ charge (fee s b false) B := by
      apply bound;intro i hi
      rw [low (h i hi),low (h i hi)];simp
    have := many pb hs pos tight cap three;omega
  obtain ⟨g,hg,lg⟩ := ex
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hg
  have gs := sm g hg
  rw [e,Multiset.card_cons] at three
  obtain ⟨y,T,ey,lo⟩ := min_item (B:=R) (by omega)
  have py := pos y (by rw [e,ey];simp)
  have low (i) (hi : i ∈ T) := lo i (by rw [ey];simp [hi])
  have ty := tight y (g ::ₘ T) (by rw [e,ey,Multiset.cons_swap])
  rw [Multiset.sum_cons] at ty
  have rest := tight g _ e
  rw [ey,Multiset.sum_cons] at rest
  rw [ey,Multiset.card_cons] at three
  by_cases high : ∃ x ∈ T, cut s b ≤ x
  · obtain ⟨x,hx,xx⟩ := high
    obtain ⟨Z,ez⟩ := Multiset.exists_cons_of_mem hx
    rw [ez,Multiset.sum_cons] at rest ty
    refine ⟨g,x,y,Z,by rw [e,ey,ez,Multiset.cons_swap y x],py,low _ hx,lg,by omega,
      by omega,by unfold cut at xx;omega,?_⟩
    by_cases z : Z=0
    · exact .inl z
    obtain ⟨j,U,ej,_⟩ := min_item (B:=Z) (by
      by_contra! n; exact z (Multiset.card_eq_zero.mp (by omega)))
    have yj := low j (by rw [ez,ej];simp)
    have ll : j≤Z.sum := by rw [ej,Multiset.sum_cons];omega
    right;refine ⟨xx,?_⟩;unfold cut at *;omega
  · push Not at high
    obtain ⟨x,Z,ez,_⟩ := min_item (B:=T) (by omega)
    have hx : x ∈ T := by rw [ez];simp
    have xs := high _ hx
    have yx := low _ hx
    have ys : y < cut s b := by omega
    have tiny : T.card = 1 := by
      by_contra ne
      have := tail_limit pb hs lg gs py ys low high (by omega) ty
      rw [e,ey] at big; omega
    rw [ez,Multiset.card_cons] at tiny
    have z := Multiset.card_eq_zero.mp (show Z.card=0 by omega)
    subst Z
    rw [ez,Multiset.sum_cons,Multiset.sum_zero] at rest ty
    refine ⟨g,x,y,0,by rw [e,ey,ez,Multiset.cons_swap y x],py,yx,lg,by omega,
      by omega,?_,.inl rfl⟩
    have := max_second pb hs gs
    rw [e,ey,ez,charge_cons,charge_cons,charge_cons,map_zero,Savings.Shift.low ys,Savings.Shift.low xs,if_pos rfl,if_pos rfl,raw,raw] at big
    omega

end Savings.Shift
