import SupportCost

/-!
Mixed `{1, 2}` trades remove the `c + K ≤ 3n + 1` restriction from `SupportRange`,
extending the bounded-support theorem to all `2K ≤ n` and `c + 4 ≤ 3n`.
Liuning Peng with Antigravity, building on `SupportCost` and `@Alex-Bouchet`'s
two-price / length-repair strategy.
-/
namespace Savings.Wide
open Savings.Shift Savings.Support
open Savings.Odd (twos twos_weight twos_sum twos_pos substitute)
variable {s b c k p : ℕ} {P : Pool} {A B R T U : Bag}

lemma raw_cap_wide (pos : Pos A) (cap : weight A+b ≤ 2*s) (tight : Tight s A)
    (kn : 2*k+2+b ≤ s) (margin : 2*b+4 ≤ s) (width : ∀ i ∈ A, i≤k) :
    charge raw A ≤ 6*s-2*b := by
  by_cases mg5 : 2*b+5 ≤ s
  · exact raw_cap pos cap tight kn mg5 width
  have heven : s = 2*b+4 := by omega
  rw [raw_total]
  by_cases zero : A.card = 0
  · rw [Multiset.card_eq_zero.mp zero];simp
  obtain ⟨a,R,e,lo⟩ := min_item (B:=A) (by omega)
  have aa : a ∈ A := by rw [e];simp
  have pa := pos a aa
  have ak := width _ aa
  have t := tight a R e
  have l := card_cost (B:=R) (a:=a) (fun i hi => lo i (by rw [e];simp [hi]))
  have rel : A.sum=a+R.sum ∧ A.card=R.card+1 := by simp [e]
  unfold weight at cap
  by_cases one : a=1
  · omega
  by_cases few : R.card ≤ 3
  · omega
  have hr4 : 4 ≤ R.card := by omega
  by_cases a2 : a = 2
  · rw [a2] at l; omega
  by_cases a3 : a = 3
  · rw [a3] at l; omega
  by_cases r4 : R.card = 4
  · rw [r4] at l; omega
  by_cases r5 : R.card = 5
  · rw [r5] at l; omega
  have off := Nat.mul_le_mul_left (a-4) (show 4 ≤ R.card by omega)
  have ee := congrArg (fun z => z*R.card) (show a-4+4=a by omega)
  change (a-4+4)*R.card = a*R.card at ee
  rw [Nat.add_mul] at ee
  omega

lemma no_regular_wide (pc : 1 ≤ b) (cs : c+b=2*s) (margin : 2*b+4 ≤ s)
    (kn : 2*k+2+b ≤ s) (width : Fits k P) (h : Best c s P)
    (avg : (6*s-2*b)*P.card ≤ charge raw P.sum) (v : B ∈ P) (bad : B.sum<s)
    (many : 2 ≤ units c B) : False := by
  have cheap : charge raw B < 6*s-2*b := by
    have := (h.ok _ v).cap
    rw [raw_total];unfold weight at *;omega
  obtain ⟨A,ha,over⟩ := average avg v cheap
  have tight : Tight s A := by
    have n : c-(c-s)=s := by omega
    have step := tight_of_ready (c:=c) (n:=c-s) (B:=B) (P:=P)
      (by rwa [n]) v (by rwa [n]) (by omega) (.inl ⟨by omega,many⟩) A ha
    rwa [n] at step
  exact (not_le_of_gt over) (raw_cap_wide (h.ok _ ha).pos (by have := (h.ok _ ha).cap; omega)
    tight kn margin (inside width ha))

lemma count_one_lb (pos : Pos B) : 2*B.card ≤ B.sum + B.count 1 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    obtain ⟨hx,hB⟩ := pos_cons.mp pos
    have := ih hB
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split_ifs <;> omega

lemma count_one_two_lb (pos : Pos B) : 3*B.card ≤ B.sum + 2*B.count 1 + B.count 2 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    obtain ⟨hx,hB⟩ := pos_cons.mp pos
    have := ih hB
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons,Multiset.count_cons]
    split_ifs <;> omega

def pairBag (a d : ℕ) : Bag := Multiset.replicate a 1 + Multiset.replicate d 2

lemma pairBag_card (a d : ℕ) : (pairBag a d).card = a + d := by
  simp [pairBag]

lemma pairBag_sum (a d : ℕ) : (pairBag a d).sum = a + 2*d := by
  simp [pairBag, mul_comm]

lemma pairBag_weight (a d : ℕ) : weight (pairBag a d) = 2*a + 3*d := by
  unfold weight
  rw [pairBag_sum, pairBag_card]
  omega

lemma pairBag_pos (a d : ℕ) : Pos (pairBag a d) := by
  apply pos_add.mpr
  constructor
  · intro x hx; rw [Multiset.mem_replicate] at hx; omega
  · intro x hx; rw [Multiset.mem_replicate] at hx; omega

lemma take_rep {x r : ℕ} (h : r ≤ B.count x) : ∃ U, B = Multiset.replicate r x + U := by
  induction r generalizing B with
  | zero => exact ⟨B, by simp⟩
  | succ r ih =>
    have hx : x ∈ B := Multiset.count_pos.mp (by omega)
    obtain ⟨V,e⟩ := Multiset.exists_cons_of_mem hx
    have hV : r ≤ V.count x := by
      rw [e, Multiset.count_cons_self] at h
      omega
    obtain ⟨U,hU⟩ := ih hV
    refine ⟨U, ?_⟩
    rw [e, hU, Multiset.replicate_succ, Multiset.cons_add]

lemma take_pair {a d : ℕ} (h1 : a ≤ B.count 1) (h2 : d ≤ B.count 2) :
    ∃ U, B = pairBag a d + U := by
  obtain ⟨V,e1⟩ := take_rep h1
  have h2' : d ≤ V.count 2 := by
    rw [e1, Multiset.count_add, Multiset.count_replicate] at h2
    simp at h2
    exact h2
  obtain ⟨U,e2⟩ := take_rep h2'
  refine ⟨U, ?_⟩
  rw [e1, e2, pairBag, add_assoc]

lemma take_twos {j : ℕ} (h1 : j ≤ B.count 1) : ∃ U, B = twos j + U :=
  take_rep h1

lemma exchange_strict (h : Worst c s P B) (cs : c+b=2*s) (few : units c B ≤ 1)
    (don : p ::ₘ R ∈ P) (pp : 2 ≤ p) (budget : b ≤ surplus R)
    (split : B = T + U) (pt : Pos T)
    (wB : p + 1 ≤ weight T + units c B)
    (wD : weight T ≤ p + 1 + units c (p ::ₘ R))
    (lt : T.sum < p) (sav : s ≤ R.sum + T.sum) : False := by
  have pb := h.best.ok _ h.mem
  have pd := h.best.ok _ don
  have cap := pb.cap
  have lim := pd.cap
  have po := pb.pos
  rw [split, pos_add] at po
  let B' := p ::ₘ U
  let D' := T + R
  have w : weight B = weight T + weight U := by rw [split, weight_add]
  have d : weight D' = weight T + weight R := weight_add _ _
  have w' : weight B' = weight U + p + 1 := weight_cons _ _
  unfold units at wB wD
  rw [weight_cons] at lim wD
  have lp : Legal c B' := ⟨pos_cons.mpr ⟨by omega, po.2⟩, by omega⟩
  have ld : Legal c D' := ⟨pos_add.mpr ⟨pt, (pos_cons.mp pd.pos).2⟩, by omega⟩
  have bd := not_same h cs few don pp budget
  obtain ⟨F,ef⟩ := Multiset.exists_cons_of_mem h.mem
  obtain ⟨W,ew⟩ := Multiset.exists_cons_of_mem (show p ::ₘ R ∈ F by
    rw [ef, Multiset.mem_cons] at don; exact don.resolve_left bd.symm)
  have pool : P = B ::ₘ (p ::ₘ R) ::ₘ W := by rw [ef, ew]
  let Q := B' ::ₘ D' ::ₘ W
  have card : Q.card = P.card := by simp [Q, pool]
  have same : Q.sum = P.sum := by
    simp only [Q, pool, Multiset.sum_cons, B', D', split]
    simp only [← Multiset.singleton_add]
    ac_rfl
  have valid (X) (hx : X ∈ Q) : Legal c X := by
    simp only [Q, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact lp
    · exact ld
    · exact h.best.ok X (by rw [pool]; simp [hx])
  have best := h.best.best Q card same valid
  have left : cost s P = loss s B + loss s (p ::ₘ R) + cost s W := by
    simp [cost, pool, add_assoc]
  have right : cost s Q = loss s B' + loss s D' + cost s W := by
    simp [cost, Q, add_assoc]
  have smB : B.sum = T.sum + U.sum := by rw [split, Multiset.sum_add]
  have smD : D'.sum = T.sum + R.sum := Multiset.sum_add _ _
  have smB' : B'.sum = p + U.sum := Multiset.sum_cons _ _
  have bad := h.bad
  unfold loss at left right
  rw [Multiset.sum_cons (a:=p) (s:=R)] at left
  omega

lemma exchange_tie (h : Worst c s P B) (cs : c+b=2*s) (few : units c B ≤ 1)
    (don : p ::ₘ R ∈ P) (pp : 2 ≤ p) (budget : b ≤ surplus R)
    (split : B = T + U) (pt : Pos T)
    (wB : p + 2 ≤ weight T)
    (wD : weight T ≤ p + 1 + units c (p ::ₘ R))
    (eqsum : T.sum = p) : False := by
  have pb := h.best.ok _ h.mem
  have pd := h.best.ok _ don
  have cap := pb.cap
  have lim := pd.cap
  have po := pb.pos
  rw [split, pos_add] at po
  let B' := p ::ₘ U
  let D' := T + R
  have w : weight B = weight T + weight U := by rw [split, weight_add]
  have d : weight D' = weight T + weight R := weight_add _ _
  have w' : weight B' = weight U + p + 1 := weight_cons _ _
  unfold units at wD
  rw [weight_cons] at lim wD
  have lp : Legal c B' := ⟨pos_cons.mpr ⟨by omega, po.2⟩, by omega⟩
  have ld : Legal c D' := ⟨pos_add.mpr ⟨pt, (pos_cons.mp pd.pos).2⟩, by omega⟩
  have same : B' + D' = B + (p ::ₘ R) := by
    unfold B' D'
    rw [split, Multiset.cons_add, Multiset.add_cons]
    congr 1; ac_rfl
  have smB : B.sum = T.sum + U.sum := by rw [split, Multiset.sum_add]
  have smD : D'.sum = T.sum + R.sum := Multiset.sum_add _ _
  have smB' : B'.sum = p + U.sum := Multiset.sum_cons _ _
  have bad := h.bad
  obtain ⟨Q,bq,mem,card,tot,eq⟩ :=
    substitute h.best h.mem don (not_same h cs few don pp budget) lp ld same (by
      unfold loss; rw [Multiset.sum_cons (a:=p) (s:=R)]; omega)
  have max := h.max Q bq card tot B' mem (by omega)
  unfold units at max
  omega

lemma rigid_wide (h : Worst c s P B) (margin : 2*b+4 ≤ s) (kn : 2*k+2+b ≤ s)
    (cs : c+b=2*s) (few : units c B ≤ 1) (don : p ::ₘ R ∈ P)
    (pp : 2 ≤ p) (pk : p ≤ k) (budget : b ≤ surplus R) :
    units c B = 0 ∧ units c (p ::ₘ R) = 0 ∧ p % 2 = 0 ∧ s ≤ R.sum + p/2 ∧
      (p = 2 ∨ B.count 2 = 0) := by
  let u := units c B
  let t := units c (p ::ₘ R)
  let n1 := B.count 1
  let n2 := B.count 2
  have lb := h.best.ok _ h.mem
  have ld := h.best.ok _ don
  have bad := h.bad
  have wb : weight B + u = c := Nat.add_sub_of_le lb.cap
  have wd : weight R + p + 1 + t = c := by
    have := ld.cap
    rw [← weight_cons]
    exact Nat.add_sub_of_le this
  have pr := (pos_cons.mp ld.pos).2.le
  have rs : 2*s ≤ 2*R.sum + p + 1 + t := by
    unfold surplus at budget
    unfold weight at wd
    omega
  have c1 := count_one_lb lb.pos
  have c12 := count_one_two_lb lb.pos
  have hn1 : 5 ≤ n1 := by
    unfold weight at wb
    change 5 ≤ B.count 1
    omega
  have h12 : 2*p + 7 ≤ 2*n1 + n2 := by
    unfold weight at wb
    change 2*p + 7 ≤ 2*B.count 1 + B.count 2
    omega
  have kill_strict (a d : ℕ) (ha : a ≤ n1) (hd : d ≤ n2)
      (wB : p + 1 ≤ 2*a + 3*d + u) (wD : 2*a + 3*d ≤ p + 1 + t)
      (lt : a + 2*d < p) (sav : s ≤ R.sum + (a + 2*d)) : False := by
    obtain ⟨U,sp⟩ := take_pair ha hd
    exact exchange_strict h cs few don pp budget sp (pairBag_pos a d)
      (by rwa [pairBag_weight]) (by rwa [pairBag_weight])
      (by rwa [pairBag_sum]) (by rwa [pairBag_sum])
  have kill_tie (a d : ℕ) (ha : a ≤ n1) (hd : d ≤ n2)
      (wB : p + 2 ≤ 2*a + 3*d) (wD : 2*a + 3*d ≤ p + 1 + t)
      (eqs : a + 2*d = p) : False := by
    obtain ⟨U,sp⟩ := take_pair ha hd
    exact exchange_tie h cs few don pp budget sp (pairBag_pos a d)
      (by rwa [pairBag_weight]) (by rwa [pairBag_weight])
      (by rwa [pairBag_sum])
  -- Case 1: t + 1 ≥ p
  by_cases bigt : p ≤ t + 1
  · by_cases fit1 : p ≤ n1
    · exact (kill_tie p 0 fit1 (Nat.zero_le _) (by omega) (by omega) (by omega)).elim
    · let d := (p - n1 + 1) / 2
      let a := p - 2*d
      exact (kill_tie a d (by dsimp [a,d]; omega) (by dsimp [d]; omega)
        (by dsimp [a,d]; omega) (by dsimp [a,d]; omega) (by dsimp [a,d]; omega)).elim
  -- Now t + 1 < p
  let w := p + 1 + t
  -- Case 2: w ≤ 2*n1
  by_cases plenty : w ≤ 2*n1
  · by_cases rigid : u = 0 ∧ t = 0 ∧ p % 2 = 0
    · obtain ⟨hu, ht, hev⟩ := rigid
      refine ⟨hu, ht, hev, by omega, ?_⟩
      by_contra! both
      have hp4 : 4 ≤ p := by omega
      have hn2 : 1 ≤ n2 := by omega
      exact kill_strict (p/2 - 1) 1 (by omega) hn2 (by omega) (by omega) (by omega) (by omega)
    · let a := w / 2
      exact (kill_strict a 0 (by dsimp [a]; omega) (Nat.zero_le _)
        (by dsimp [a, w]; omega) (by dsimp [a, w]; omega)
        (by dsimp [a, w]; omega) (by dsimp [a, w]; omega)).elim
  -- Case 3: 2*n1 < w and t + 1 < p
  let q := (w - 2*n1) / 3
  let r := (w - 2*n1) % 3
  let a0 := n1 - r
  let d0 := q + r
  have hr : r < 3 := Nat.mod_lt _ (by omega)
  have hwd0 : 2*a0 + 3*d0 = w := by dsimp [a0, d0, q, r]; omega
  have h3d0 : 3*d0 ≤ w - 2*n1 + 4 := by dsimp [d0, q, r]; omega
  have ha0 : a0 ≤ n1 := Nat.sub_le _ _
  have hd0 : d0 ≤ n2 := by omega
  by_cases room : w + d0 < 2*p
  · exact (kill_strict a0 d0 ha0 hd0 (by omega) (by omega) (by omega) (by omega)).elim
  -- Subcase 3b: 2*p ≤ w + d0 => 2*p + 2*n1 ≤ 4*t + 8
  have hlarge : 2*p + 2*n1 ≤ 4*t + 8 := by omega
  let sT := w / 2
  by_cases sm : sT ≤ n1
  · exact (kill_strict n1 0 le_rfl (Nat.zero_le _)
      (by omega) (by omega) (by omega) (by omega)).elim
  · let d := (sT - n1 + 1) / 2
    let a := sT - 2*d
    have hd_bound : 4*d ≤ p + t - 2*n1 + 3 := by dsimp [d, sT, w]; omega
    have hdt : d + 1 ≤ t := by omega
    exact (kill_strict a d (by dsimp [a, d]; omega) (by dsimp [d, sT, w]; omega)
      (by dsimp [a, d, sT, w]; omega) (by dsimp [a, d, sT, w]; omega)
      (by dsimp [a, d, sT, w]; omega) (by dsimp [a, d, sT, w]; omega)).elim

lemma three_wide (h : Worst c s P B) (margin : 2*b+4 ≤ s) (kn : 2*k+2+b ≤ s)
    (cs : c+b=2*s) (z : units c B = 0) (don : p ::ₘ R ∈ P)
    (pp : 2 ≤ p) (pk : p ≤ k) (budget : b ≤ surplus R)
    (partner : ∃ q ∈ R, p ≤ q) (ha : A ∈ P) (aa : 2 ≤ units c A) : False := by
  obtain ⟨_,tz,even,save,extra⟩ := rigid_wide h margin kn cs (by omega) don pp pk budget
  have bd := not_same h cs (by omega) don pp budget
  have ab : A ≠ B := by intro e; rw [e] at aa; omega
  have ad : A ≠ p ::ₘ R := by intro e; rw [e] at aa; omega
  have ld := h.best.ok _ don
  have la := h.best.ok _ ha
  have lb := h.best.ok _ h.mem
  have limit := ld.cap
  rw [weight_cons] at limit
  obtain ⟨q,hq,pq⟩ := partner
  obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hq
  have rwgt : weight R = weight U + q + 1 := by rw [eu,weight_cons]
  let j := p/2
  have ej : p = 2*j := by unfold j; omega
  have c1 := count_one_lb lb.pos
  have c12 := count_one_two_lb lb.pos
  have wb : weight B = c := by unfold units at z; have := lb.cap; omega
  have bad := h.bad
  have enough : j + 1 ≤ B.count 1 := by
    rcases extra with rfl | z2
    · unfold weight at wb; omega
    · unfold weight at wb; omega
  obtain ⟨T,et⟩ := take_twos enough
  let B' := p ::ₘ T
  let D' := twos j + R
  let A' := 1 ::ₘ A
  have wb' : weight B = 2*(j+1)+weight T := by rw [et,weight_add,twos_weight]
  have wB : weight B' = weight T+p+1 := weight_cons _ _
  have wD : weight D' = 2*j + weight R := by unfold D';rw [weight_add,twos_weight]
  have wA : weight A' = weight A+1+1 := weight_cons _ _
  have sb : B.sum = j+1+T.sum := by rw [et,Multiset.sum_add,twos_sum]
  have sB : B'.sum = p+T.sum := Multiset.sum_cons _ _
  have sD : D'.sum = j+R.sum := by unfold D';rw [Multiset.sum_add,twos_sum]
  have sA : A'.sum = 1+A.sum := Multiset.sum_cons _ _
  have posT : Pos T := (pos_add.mp (et ▸ lb.pos : Pos (twos (j+1)+T))).2
  have posR := (pos_cons.mp ld.pos).2
  have cb := lb.cap
  unfold units at z aa
  have lB : Legal c B' := ⟨pos_cons.mpr ⟨by omega,posT⟩,by omega⟩
  have lD : Legal c D' := ⟨pos_add.mpr ⟨twos_pos _,posR⟩,by omega⟩
  have lA : Legal c A' := ⟨pos_cons.mpr ⟨le_rfl,la.pos⟩,by omega⟩
  obtain ⟨F,ef⟩ := Multiset.exists_cons_of_mem h.mem
  obtain ⟨G,eg⟩ := Multiset.exists_cons_of_mem (show p ::ₘ R ∈ F by
    rw [ef,Multiset.mem_cons] at don;exact don.resolve_left bd.symm)
  obtain ⟨W,ew⟩ := Multiset.exists_cons_of_mem (show A ∈ G by
    rw [ef,eg,Multiset.mem_cons,Multiset.mem_cons] at ha
    exact (ha.resolve_left ab).resolve_left ad)
  have pool : P=B ::ₘ (p ::ₘ R) ::ₘ A ::ₘ W := by rw [ef,eg,ew]
  let Q := B' ::ₘ D' ::ₘ A' ::ₘ W
  have card : Q.card=P.card := by simp [Q,pool]
  have same : Q.sum=P.sum := by
    have e : twos (j+1)=1 ::ₘ twos j := Multiset.replicate_succ _ _
    simp only [Q,pool,Multiset.sum_cons,B',D',A',et,e]
    simp only [← Multiset.singleton_add]
    ac_rfl
  have valid (X) (hx : X ∈ Q) : Legal c X := by
    simp only [Q,Multiset.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|hx
    · exact lB
    · exact lD
    · exact lA
    · exact h.best.ok X (by rw [pool];simp [hx])
  have best := h.best.best Q card same valid
  have left : cost s P = loss s B + loss s (p ::ₘ R) + loss s A + cost s W := by
    simp [cost,pool,add_assoc]
  have right : cost s Q = loss s B' + loss s D' + loss s A' + cost s W := by
    simp [cost,Q,add_assoc]
  change s ≤ R.sum+j at save
  have eq : cost s Q = cost s P ∧ B'.sum < s := by
    unfold loss at left right
    have e : (p ::ₘ R).sum = p+R.sum := Multiset.sum_cons _ _
    omega
  have bq : Best c s Q := by
    refine ⟨valid,fun X cx sx good => ?_⟩
    rw [eq.1]
    exact h.best.best X (cx.trans card) (sx.trans same) good
  have high := h.max Q bq card same B' (by simp [Q]) eq.2
  unfold units at high
  omega

lemma unit_needs_two_wide (margin : 2*b+4 ≤ s) (kn : 2*k+2+b ≤ s)
    (cs : c+b=2*s) (leg : Legal c A) (one : units c A=1)
    (poorA : ¬ Rich b A) (width : ∀ i ∈ A, i≤k) : 1 ≤ A.count 1 := by
  by_contra! few
  have po := leg.pos
  have all (i) (hi : i ∈ A) : 2 ≤ i := by
    have := po i hi
    have bad : i ≠ 1 := by
      intro e
      subst i
      have := Multiset.count_pos.mpr hi
      omega
    omega
  unfold units at one
  have nz : 1 ≤ A.card := by
    by_contra! bad
    rw [Multiset.card_eq_zero.mp (show A.card=0 by omega)] at one
    simp [weight] at one; omega
  obtain ⟨p,R,e,lo⟩ := min_item nz
  have pp := all p (by rw [e];simp)
  have pk := width p (by rw [e];simp)
  have r (i) (hi : i ∈ R) : p ≤ i := lo i (by rw [e];simp [hi])
  rw [e,weight_cons] at one
  by_cases er : R = 0
  · rw [er] at one
    simp only [weight,Multiset.sum_zero,Multiset.card_zero] at one
    omega
  · have enough : 1 ≤ R.card := by
      by_contra! bad; exact er (Multiset.card_eq_zero.mp (by omega))
    obtain ⟨q,T,u,_⟩ := min_item enough
    have qm : q ∈ R := by rw [u];simp
    have pq := r q qm
    have le := card_cost r
    have le2 := Nat.mul_le_mul_right R.card (show (if p=2 then 2 else 3) ≤ p by split_ifs <;> omega)
    apply (poorA ⟨p,R,e,pp,?_,q,qm,pq⟩).elim
    unfold surplus
    unfold weight at one
    split_ifs at le2 <;> omega

lemma source_wide (h : Worst c s P B) (margin : 2*b+4 ≤ s) (kn : 2*k+2+b ≤ s)
    (cs : c+b=2*s) (z : units c B=0)
    (width : Fits k P) (empty : ∀ A ∈ P, Rich b A → units c A=0)
    (tw : P.sum.count 1 ≤ amount c P) : ∃ A ∈ P, 2 ≤ units c A := by
  by_contra! small
  have all (X : Pool) (sub : ∀ A ∈ X, A ∈ P) : amount c X ≤ X.sum.count 1 := by
    induction X using Multiset.induction_on with
    | empty => simp [amount]
    | cons A X ih =>
      have ha := sub A (by simp)
      have le : units c A ≤ A.count 1 := by
        have := small A ha
        by_cases u : units c A = 1
        · rw [u]
          apply unit_needs_two_wide margin kn cs (h.best.ok _ ha) u _ (inside width ha)
          intro rich
          have := empty A ha rich;omega
        · omega
      have := ih (fun Y hy => sub Y (by simp [hy]))
      have e : amount c (A ::ₘ X) = units c A + amount c X := by simp [amount]
      rw [e,Multiset.sum_cons,Multiset.count_add];omega
  obtain ⟨X,e⟩ := Multiset.exists_cons_of_mem h.mem
  have := all X fun Y hy => by rw [e];simp [hy]
  obtain ⟨T,t⟩ := spare_twos (j:=1) h cs (by omega) (by omega)
  have ht := Multiset.count_pos.mpr (show 1 ∈ B by rw [t];simp [twos])
  have ex : amount c P = units c B + amount c X := by simp [amount,e]
  rw [ex,e,Multiset.sum_cons,Multiset.count_add] at tw
  omega

theorem repair (pb : 1 ≤ b) (margin : 2*b+4 ≤ s) (kn : 2*k+2+b ≤ s) (cs : c+b=2*s)
    (width : Fits k P) (h : Best c s P)
    (avg : (6*s-2*b)*P.card ≤ charge raw P.sum)
    (price : s*P.card ≤ charge index P.sum)
    (tw : P.sum.count 1 ≤ amount c P) : ∀ B ∈ P, s ≤ B.sum := by
  intro B hb
  by_contra! bad
  obtain ⟨Q,C,card,cover,w⟩ := worst_exists h hb bad
  have wq : Fits k Q := by unfold Fits;rw [cover];exact width
  have few : units c C ≤ 1 := by
    by_contra! many
    exact no_regular_wide pb cs margin kn wq w.best (by rw [card,cover];exact avg) w.mem w.bad many
  obtain ⟨D,hd,hdon⟩ := rich pb (by omega) (by omega) wq w.best w.mem (poor_bad w cs few)
    (by rw [card,cover];exact price)
  have tzero (D) (v : D ∈ Q) (richD : Rich b D) : units c D=0 := by
    obtain ⟨p,R,rfl,pp,u,_⟩ := richD
    exact (rigid_wide w margin kn cs few v pp (inside wq v p (by simp)) u).2.1
  obtain ⟨p,R,e,pp,u,part⟩ := hdon
  subst D
  have pk := inside wq hd p (by simp)
  have z := (rigid_wide w margin kn cs few hd pp pk u).1
  have h1 := total_units h
  have h2 := total_units w.best
  rw [cover,card] at h2
  obtain ⟨A,ha,aa⟩ := source_wide w margin kn cs z wq tzero (by rw [cover];omega)
  exact three_wide w margin kn cs z hd pp pk u part ha aa
end Savings.Wide
