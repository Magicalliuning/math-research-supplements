import LinearLow
namespace Savings.Linear
variable {s b i g : ℕ} {R B : Bag}

lemma second_many (pb : 1 ≤ b) (hs : 64*b ≤ s) (pr : Pos R)
    (lg : s/2 ≤ g) (gs : g < s)
    (tight : Tight s (g ::ₘ R)) (many : 3 ≤ R.card) :
    charge (costAt s b true) (g ::ₘ R) ≤ 6*s-2*b := by
  obtain ⟨y,T,e,lo⟩ := min_item (B:=R) (by omega)
  have py := pr y (by rw [e];simp)
  have tx := tight y (g ::ₘ T) (by rw [e,Multiset.cons_swap])
  rw [Multiset.sum_cons] at tx
  have rel : R.sum = y+T.sum ∧ R.card = T.card+1 := by simp [e]
  have tc := card_cost (B:=T) (a:=y) (fun i hi => lo i (by rw [e];simp [hi]))
  have extra0 : 2*y+T.card ≤ T.sum+2 := by
    nlinarith [Nat.mul_le_mul_left (y-1) (show 2 ≤ T.card by omega),show y-1+1=y by omega]
  have very (i) (hi : i ∈ R) : i < s/2 := by
    obtain ⟨V,hv⟩ := Multiset.exists_cons_of_mem hi
    rw [hv,Multiset.card_cons] at many
    obtain ⟨j,U,eu,_⟩ := min_item (B:=V) (by omega)
    have juu : g ::ₘ R = j ::ₘ g ::ₘ i ::ₘ U := by
      rw [hv,eu,Multiset.cons_swap i j,Multiset.cons_swap g j]
    have w := tight j _ juu
    simp only [Multiset.sum_cons] at w
    rw [eu,Multiset.card_cons] at many
    have po : Pos U := by
      rw [hv,eu,pos_cons,pos_cons] at pr
      exact pr.2.2
    have := po.le
    omega
  have f : costAt s b true g ≤ 6*g-2*b := by
    rw [costAt,if_neg (by omega),if_pos ⟨rfl,lg⟩]
    omega
  have fe : charge (costAt s b true) R ≤ 4*R.sum + 2*R.card + charge (bonus s b) R :=
    upper (fun i hi => upper_low (by have := very i hi; omega) (.inr (very i hi)))
  rw [charge_cons]
  by_cases hit : ∃ w ∈ R, 3*s ≤ 10*w ∧ 5*w ≤ 2*s
  · obtain ⟨w,hw,ws,_⟩ := hit
    have wc : w ∈ T := by
      rw [e,Multiset.mem_cons] at hw
      rcases hw with h|h
      · omega
      · exact h
    obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem wc
    have po : Pos U := by
      rw [e,eu,pos_cons,pos_cons] at pr
      exact pr.2.2
    have le := po.le
    have relT : T.sum = w+U.sum ∧ T.card = U.card+1 := by simp [eu]
    have ex : charge (bonus s b) R ≤ 12*b := by
      rw [e,charge_cons,bonus_zero (by omega),zero_add]
      exact half_cap hs pb (by omega)
    have vy : y + U.card ≤ U.sum + 1 := by
      have k := card_cost (B:=U) (a:=y) (fun v hv => lo v (by rw [e,eu];simp [hv]))
      have one : 1 ≤ U.card := by omega
      exact le_of_eq_of_le (show y + U.card = _ from rfl)
        (by nlinarith [Nat.mul_le_mul_left (y-1) one,show y-1+1=y by omega,
          congrArg (fun z => z*U.card) (show y-1+1=y by omega)])
    omega
  · rw [no_bonus hit] at fe
    omega

lemma second (pb : 1 ≤ b) (hs : 64*b ≤ s) (pos : Pos B) (tight : Tight s B) (cap : weight B+b ≤ 2*s)
    (big : 6*s-2*b < charge (costAt s b true) B) :
    ∃ g x y : ℕ, B = {g,x,y} ∧ 1 ≤ y ∧ y ≤ x ∧ g < s ∧ s/2 ≤ g ∧
      g+x < s ∧ x+y < s ∧ 3*s < 8*x+22*b := by
  have two : 2 ≤ B.card := by
    by_contra! tiny
    induction B using Multiset.induction_on with
    | empty => simp at big
    | cons a B _ =>
      rw [Multiset.card_cons] at tiny
      have z := Multiset.card_eq_zero.mp (show B.card=0 by omega)
      rw [charge_cons,z,map_zero] at big
      by_cases sm : a < s
      · have := second_cap hs pb sm;omega
      · rw [costAt,if_pos (by omega)] at big;omega
  have small := other_small tight two pos
  have three : 3 ≤ B.card := by
    by_contra! h
    obtain ⟨i,T,e,_⟩ := min_item (B:=B) (by omega)
    rw [e,Multiset.card_cons] at h two
    obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
    have h₁ := second_cap hs pb (small i (by rw [e];simp))
    have h₂ := second_cap hs pb (small j (by rw [e];simp))
    have eq : B = i ::ₘ j ::ₘ 0 := e
    rw [eq,charge_cons,charge_cons,map_zero] at big
    omega
  have ex : ∃ g ∈ B, s/2 ≤ g := by
    by_contra! h
    exact (not_le_of_gt big) (tight_low pb hs pos tight three cap (fun i hi => .inr (h i hi)))
  obtain ⟨g,hg,lg⟩ := ex
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hg
  have gs := small g hg
  have pr : Pos R := (pos_cons.mp (e ▸ pos : Pos (g ::ₘ R))).2
  have card : R.card = 2 := by
    rw [e,Multiset.card_cons] at three
    by_contra ne
    rw [e] at big tight
    have := second_many pb hs pr lg gs tight (by omega)
    omega
  obtain ⟨y,T,ey,lo⟩ := min_item (B:=R) (by omega)
  rw [ey,Multiset.card_cons] at card
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
  have py := pr y (by rw [ey];simp)
  have yx := lo x (by rw [ey];simp)
  have xy := tight g _ e
  rw [ey,Multiset.sum_cons,Multiset.sum_singleton] at xy
  have gx := tight y (g ::ₘ {x}) (by rw [e,ey,Multiset.cons_swap])
  rw [Multiset.sum_cons,Multiset.sum_singleton] at gx
  have eq : B = g ::ₘ x ::ₘ y ::ₘ 0 := by
    rw [e,ey];change g ::ₘ y ::ₘ x ::ₘ 0 = _;rw [Multiset.cons_swap y x]
  refine ⟨g,x,y,eq,py,yx,gs,lg,gx,by omega,?_⟩
  by_cases hi : s/2 ≤ x
  · omega
  rw [eq,charge_cons,charge_cons,charge_cons,map_zero] at big
  have g3 := second_cap hs pb gs
  have ex := upper_low (u:=true) (b:=b) (s:=s) (i:=x) (by omega) (.inr (by omega))
  have ey := upper_low (u:=true) (b:=b) (s:=s) (i:=y) (by omega) (.inr (by omega))
  have := bonus_small s b x
  have := bonus_small s b y
  unfold base raw at ex ey
  omega
end Savings.Linear
