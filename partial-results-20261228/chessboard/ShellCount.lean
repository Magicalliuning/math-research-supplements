import Wings

open Finset
namespace Chess
namespace Shell

abbrev Relation := ℤ → ℤ → Prop

def High (n p : ℕ) (R : Relation) : Prop :=
  ∃ x y, Diamond n x y ∧ R x y ∧ (p : ℤ) ≤ x

def Low (n p : ℕ) (R : Relation) : Prop :=
  ∃ x y, Diamond n x y ∧ R x y ∧ x ≤ -(p : ℤ)

def Meets (n : ℕ) (h : ℤ) (R : Relation) : Prop :=
  ∃ x, Diamond n x h ∧ R x h

noncomputable def bit (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

theorem at_most {P Q : Prop} (h : P → Q → False) : bit P + bit Q ≤ 1 := by
  classical
  unfold bit
  split_ifs <;> first | omega | tauto

theorem bit_pos {P : Prop} (h : P) : bit P = 1 := by
  classical
  unfold bit
  exact if_pos h

theorem bit_nonneg {P : Prop} : bit P ≤ 1 := by
  classical
  unfold bit
  split <;> omega

/-- Use a sign choice for the dominant term of a strict strip. -/
theorem orient {R : Relation} (h : AffineTrace R) :
    ∃ a b : ℤ, 0 < a ∧ ∀ x y X Y, R x y → R X Y →
      a*(X-x) + b*(Y-y) < 2*a := by
  obtain ⟨a,b,ha,_,hw⟩ := h
  rcases le_total a 0 with hs|hs
  · rw [abs_of_nonpos hs] at ha
    refine ⟨-a,-b,ha,?_⟩
    intro x y X Y h₁ h₂
    have hd := (abs_lt.mp (hw x y X Y h₁ h₂).1).2
    rw [abs_of_nonpos hs] at hd
    linarith
  · rw [abs_of_nonneg hs] at ha
    refine ⟨a,b,ha,?_⟩
    intro x y X Y h₁ h₂
    have hd := (abs_lt.mp (hw X Y x y h₂ h₁).1).2
    rw [abs_of_nonneg hs] at hd
    exact hd

theorem separation {n p q : ℕ} (hs : p + q = n+1)
    {x y X Y : ℤ} (hp : Diamond n X Y) (hq : Diamond n x y)
    (h₁ : p ≤ X) (h₂ : |y| = (q:ℤ)) :
    2 ≤ X-x ∧ - (q:ℤ) < Y ∧ Y < q := by
  unfold Diamond at hp hq
  simp only [abs_eq_max_neg] at hp hq h₂
  omega

theorem noncross {R : Relation} {n p q : ℕ} (hs : p + q = n+1)
    (hr : AffineTrace R) :
    bit (High n p R) + bit (Low n p R) +
      bit (Meets n q R) + bit (Meets n (-(q:ℤ)) R) ≤ 2 := by
  obtain ⟨a,b,ha,hw⟩ := orient hr
  have aux {x y X Y : ℤ} (w : R x y) (w' : R X Y) (sep : 2 ≤ X-x)
      (sgn : 0 ≤ b*(Y-y)) : False := by
    have := mul_le_mul_of_nonneg_left sep ha.le
    linarith [hw x y X Y w w']
  rcases le_total 0 b with h|h
  · have h₁ : High n p R → Meets n (-(q:ℤ)) R → False := by
      rintro ⟨X,Y,hp,r,hx⟩ ⟨x,hq,t⟩
      obtain ⟨hh,hY,_⟩ := separation hs hp hq hx (by simp)
      exact aux t r hh (mul_nonneg h (by omega))
    have h₂ : Low n p R → Meets n q R → False := by
      rintro ⟨x,y,hp,r,hx⟩ ⟨X,hq,t⟩
      unfold Diamond at hp hq
      simp only [abs_eq_max_neg] at hp hq
      exact aux r t (by omega) (mul_nonneg h (by omega))
    have h₃ := at_most h₁
    have h₄ := at_most h₂
    omega
  · have h₁ : High n p R → Meets n q R → False := by
      rintro ⟨X,Y,hp,r,hx⟩ ⟨x,hq,t⟩
      obtain ⟨hh,_,hY⟩ := separation hs hp hq hx (by simp)
      exact aux t r hh (mul_nonneg_of_nonpos_of_nonpos h (by omega))
    have h₂ : Low n p R → Meets n (-(q:ℤ)) R → False := by
      rintro ⟨x,y,hp,r,hx⟩ ⟨X,hq,t⟩
      unfold Diamond at hp hq
      simp only [abs_eq_max_neg] at hp hq
      exact aux r t (by omega) (mul_nonneg_of_nonpos_of_nonpos h (by omega))
    have h₃ := at_most h₁
    have h₄ := at_most h₂
    omega

/-- All slots at height h, indexed by the range of their count. -/
def point (n : ℕ) (h : ℤ) (j : ℕ) : ℤ := 2*(j:ℤ) - ((n:ℤ)-1-|h|)

noncomputable def layer (n : ℕ) (h : ℤ) (R : Relation) : Finset ℕ := by
  classical
  exact (range (n-h.natAbs)).filter fun j => R h (point n h j)

theorem point_inside {n : ℕ} {h : ℤ} {j : ℕ} (hj : j < n-h.natAbs) :
    Diamond n h (point n h j) := by
  have hv := Int.natCast_natAbs h
  unfold Diamond point
  simp only [abs_eq_max_neg] at *
  omega

theorem same_fiber {n : ℕ} {h : ℤ} {R : Relation} (hr : AffineTrace R) :
    (layer n h (fun x y => R y x)).card ≤ bit (Meets n h R) := by
  classical
  have hw : (layer n h (fun x y => R y x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_,p⟩ := mem_filter.mp hi
    obtain ⟨_,q⟩ := mem_filter.mp hj
    have hs := aff_lip hr p q
    unfold point at hs
    simp only [abs_eq_max_neg] at hs
    omega
  by_cases hc : (layer n h (fun x y => R y x)).Nonempty
  · obtain ⟨i,hi⟩ := hc
    obtain ⟨hm,hp⟩ := mem_filter.mp hi
    have he : Meets n h R := ⟨_,diamond_flip (point_inside (mem_range.mp hm)),hp⟩
    rw [bit_pos he]
    exact hw
  · rw [not_nonempty_iff_eq_empty.mp hc,card_empty]
    omega


variable {ι κ : Type}

noncomputable def used (n : ℕ) (h : ℤ) (s : Finset ι) (L : ι → Relation) :=
  s.biUnion fun i => layer n h (L i)

noncomputable def load (n p : ℕ) (s : Finset ι) (L : ι → Relation) :=
  (used n p s L).card + (used n (-(p:ℤ)) s L).card

noncomputable def reachCount (n p : ℕ) (s : Finset ι) (L : ι → Relation) :=
  ∑ i ∈ s, (bit (High n p (L i)) + bit (Low n p (L i)))

noncomputable def atLevel (n : ℕ) (h : ℤ) (s : Finset ι) (L : ι → Relation) :=
  ∑ i ∈ s, bit (Meets n h (L i))

theorem atLevel_le (n : ℕ) (h : ℤ) (s : Finset ι) (L : ι → Relation) :
    atLevel n h s L ≤ s.card := by
  have he : (∑ _i ∈ s, (1:ℕ)) = s.card := by simp
  refine le_trans ?_ he.le
  exact sum_le_sum (fun i _ => bit_nonneg)

theorem layer_cost {n : ℕ} (s : Finset ι) (t : Finset κ) {L : ι → Relation} {R : κ → Relation}
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    (h : ℤ) :
    n-h.natAbs ≤ (used n h s L).card + atLevel n h t R := by
  classical
  let S (i : κ) := layer n h (fun x y => R i y x)
  have hb : range (n-h.natAbs) ⊆ used n h s L ∪ t.biUnion S := by
    intro j hj
    rcases hc _ _ (point_inside (mem_range.mp hj) (n:=n) (h:=h)) with ⟨i,hi,p⟩|⟨i,hi,p⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,p⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,p⟩⟩)
  have hlen := (card_le_card hb).trans (card_union_le _ _)
  rw [card_range] at hlen
  refine hlen.trans (Nat.add_le_add_left ?_ _)
  exact (card_biUnion_le (s:=t) (t:=S)).trans
    (sum_le_sum (fun i hi => same_fiber (hR _ hi)))

theorem layer_reach {n p q : ℕ} (s : Finset ι) (t : Finset κ)
    {L : ι → Relation} {R : κ → Relation} (hs : p+q=n+1)
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u)) :
    2*(n-p) + reachCount n q t R ≤ load n p s L + 2*t.card := by
  have h₁ := layer_cost s t hR hc (p:ℤ)
  have h₂ := layer_cost s t hR hc (-(p:ℤ))
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at h₁ h₂
  have hsum : reachCount n q t R + atLevel n p t R + atLevel n (-(p:ℤ)) t R ≤
      ∑ _i ∈ t, (2:ℕ) := by
    unfold reachCount atLevel
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum (fun i hi => noncross (p:=q) (q:=p) (by omega) (hR i hi))
  simp at hsum
  unfold load
  omega

theorem rectangle_cost {n p q : ℕ} (s : Finset ι) (t : Finset κ)
    {L : ι → Relation} {R : κ → Relation} (hs : p+q=n+1)
    (hL : ∀ i ∈ s, AffineTrace (L i)) (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u)) :
    2*(n-1) + reachCount n p s L + reachCount n q t R ≤
      load n p s L + load n q t R + 2*(s.card+t.card) := by
  have h₁ := layer_reach s t hs hR hc
  have h₂ := layer_reach t s (p:=q) (q:=p) (n:=n) (by omega) hL
    (fun v u hd => (hc u v (diamond_flip hd)).symm)
  omega

theorem positive_extremes {n p : ℕ} (s : Finset ι) (t : Finset κ)
    {L : ι → Relation} {R : κ → Relation}
    (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u))
    (hs : t.card+p < n) : 2 ≤ reachCount n p s L := by
  classical
  have aux (z : ℤ) (hz : z.natAbs = p) :
      ∃ i ∈ s, ∃ v, Diamond n z v ∧ L i z v := by
    have h := layer_cost s t hR hc z
    have := atLevel_le n z t R
    have hp : 0 < (used n z s L).card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp hp
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hj
    obtain ⟨hr,hw⟩ := mem_filter.mp he
    exact ⟨i,hi,_,point_inside (mem_range.mp hr),hw⟩
  obtain ⟨i,hi,v,hv,hw⟩ := aux p (by simp)
  obtain ⟨j,hj,u,hu,hx⟩ := aux (-(p:ℤ)) (by simp)
  have a : High n p (L i) := ⟨p,v,hv,hw,le_rfl⟩
  have b : Low n p (L j) := ⟨-(p:ℤ),u,hu,hx,le_rfl⟩
  have hi' := single_le_sum (f:=fun k => bit (High n p (L k))) (fun _ _ => Nat.zero_le _) hi
  have hj' := single_le_sum (f:=fun k => bit (Low n p (L k))) (fun _ _ => Nat.zero_le _) hj
  rw [bit_pos a] at hi'
  rw [bit_pos b] at hj'
  rw [reachCount,sum_add_distrib]
  omega

theorem outer_two {n : ℕ} (s : Finset ι) (t : Finset κ)
    {L : ι → Relation} {R : κ → Relation} (hf : s.card+t.card < n-1)
    (hL : ∀ i ∈ s, AffineTrace (L i)) (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u)) :
    2 ≤ load n (n-t.card) s L := by
  have hx := positive_extremes t s (p:=t.card+1) (n:=n) hL
    (fun v u hd => (hc u v (diamond_flip hd)).symm) (by omega)
  have h₁ := layer_reach s t (p:=n-t.card) (q:=t.card+1) (by omega) hR hc
  omega


def Above (n q : ℕ) (R : Relation) : Prop :=
  ∃ x y, Diamond n x y ∧ R x y ∧ (q:ℤ) ≤ y

def Below (n q : ℕ) (R : Relation) : Prop :=
  ∃ x y, Diamond n x y ∧ R x y ∧ y ≤ -(q:ℤ)

theorem four_caps {n p q : ℕ} {R : Relation}
    (hs : p+q = n+1) (hr : AffineTrace R) :
    bit (High n p R) + bit (Low n p R) +
      bit (Above n q R) + bit (Below n q R) ≤ 2 := by
  obtain ⟨a,b,ha,hw⟩ := orient hr
  have aux {x y X Y : ℤ} (w : R x y) (w' : R X Y) (sep : 2 ≤ X-x)
      (sgn : 0 ≤ b*(Y-y)) : False := by
    have := mul_le_mul_of_nonneg_left sep ha.le
    linarith [hw x y X Y w w']
  rcases le_total 0 b with h|h
  · have h₁ : High n p R → Below n q R → False := by
      rintro ⟨X,Y,hp,r,hx⟩ ⟨x,y,hq,t,hy⟩
      unfold Diamond at hp hq
      simp only [abs_eq_max_neg] at hp hq
      exact aux t r (by omega) (mul_nonneg h (by omega))
    have h₂ : Low n p R → Above n q R → False := by
      rintro ⟨x,y,hp,r,hx⟩ ⟨X,Y,hq,t,hy⟩
      unfold Diamond at hp hq
      simp only [abs_eq_max_neg] at hp hq
      exact aux r t (by omega) (mul_nonneg h (by omega))
    have h₃ := at_most h₁
    have h₄ := at_most h₂
    omega
  · have h₁ : High n p R → Above n q R → False := by
      rintro ⟨X,Y,hp,r,hx⟩ ⟨x,y,hq,t,hy⟩
      unfold Diamond at hp hq
      simp only [abs_eq_max_neg] at hp hq
      exact aux t r (by omega) (mul_nonneg_of_nonpos_of_nonpos h (by omega))
    have h₂ : Low n p R → Below n q R → False := by
      rintro ⟨x,y,hp,r,hx⟩ ⟨X,Y,hq,t,hy⟩
      unfold Diamond at hp hq
      simp only [abs_eq_max_neg] at hp hq
      exact aux r t (by omega) (mul_nonneg_of_nonpos_of_nonpos h (by omega))
    have h₃ := at_most h₁
    have h₄ := at_most h₂
    omega

theorem shifted_layers {n p q i j : ℕ} (s : Finset ι) (t : Finset κ)
    {L : ι → Relation} {R : κ → Relation}
    (hs : p+q=n+1) (hi : p ≤ i) (hj : p ≤ j)
    (hR : ∀ w ∈ t, AffineTrace (R w))
    (hc : ∀ u v, Diamond n u v → (∃ w ∈ s, L w u v) ∨ (∃ w ∈ t, R w v u)) :
    (n-i)+(n-j)+reachCount n q t R ≤
       (used n i s L).card + (used n (-(j:ℤ)) s L).card + 2*t.card := by
  have h₁ := layer_cost s t hR hc (i:ℤ)
  have h₂ := layer_cost s t hR hc (-(j:ℤ))
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at h₁ h₂
  have hsum : reachCount n q t R + atLevel n i t R + atLevel n (-(j:ℤ)) t R ≤
      ∑ _w ∈ t, (2:ℕ) := by
    unfold reachCount atLevel
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro w hw
    have xpos : bit (Meets n i (R w)) ≤ bit (Above n p (R w)) := by
      by_cases he : Meets n i (R w)
      · obtain ⟨x,hx,hv⟩ := he
        have := bit_pos (P:=Above n p (R w)) ⟨x,i,hx,hv,by omega⟩
        rw [this]
        exact bit_nonneg
      · simp [bit,he]
    have xneg : bit (Meets n (-(j:ℤ)) (R w)) ≤ bit (Below n p (R w)) := by
      by_cases he : Meets n (-(j:ℤ)) (R w)
      · obtain ⟨x,hx,hv⟩ := he
        have := bit_pos (P:=Below n p (R w)) ⟨x,-(j:ℤ),hx,hv,by omega⟩
        rw [this]
        exact bit_nonneg
      · simp [bit,he]
    have hx := four_caps (p:=q) (q:=p) (n:=n) (by omega) (hR w hw)
    omega
  simp at hsum
  omega

theorem outer_pair {n : ℕ} (s : Finset ι) (t : Finset κ)
    {L : ι → Relation} {R : κ → Relation} (hf : s.card+t.card < n-1)
    (hL : ∀ i ∈ s, AffineTrace (L i)) (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u)) :
    let p := n-t.card
    (0 < (used n p s L).card ∨ 0 < (used n (-((p+1:ℕ):ℤ)) s L).card) ∧
    (0 < (used n (-(p:ℤ)) s L).card ∨ 0 < (used n (p+1:ℕ) s L).card) := by
  intro p
  have hx := positive_extremes t s (p:=t.card+1) (n:=n) hL
    (fun v u hd => (hc u v (diamond_flip hd)).symm) (by omega)
  have he : p+(t.card+1)=n+1 := by unfold p; omega
  have h₁ := shifted_layers s t (i:=p) (j:=p+1) he le_rfl (Nat.le_succ p) hR hc
  have h₂ := shifted_layers s t (i:=p+1) (j:=p) he (Nat.le_succ p) le_rfl hR hc
  constructor <;> unfold p at * <;> omega

theorem excess {n p q : ℕ} (s : Finset ι) (t : Finset κ)
    {L : ι → Relation} {R : κ → Relation} (hf : s.card+t.card < n-1)
    (hs : p+q=n+1)
    (hL : ∀ i ∈ s, AffineTrace (L i)) (hR : ∀ i ∈ t, AffineTrace (R i))
    (hc : ∀ u v, Diamond n u v → (∃ i ∈ s, L i u v) ∨ (∃ i ∈ t, R i v u)) :
    reachCount n p s L + reachCount n q t R + 2 ≤ load n p s L + load n q t R := by
  have := rectangle_cost s t hs hL hR hc
  omega

end Shell
end Chess
