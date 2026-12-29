import Powers
/-!
# Consecutive blocks with a common minimum starter

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

def EvenSlots (w g : ℕ → ℕ) := (∀ j, g j < 10) ∧ ∀ j, g (2*j) = w j

lemma periodic_zero {w : ℕ → ℕ} {p : ℕ} (h : Function.Periodic w p)
    (n : ℕ) : w (p*n) = w 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,h _,ih]

/-- Put the extra first digit of the lift in the left context. At a whole
period the next forced digit is nonzero, so the last digit can be free. -/
theorem free_units {t : ℕ} (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10)
    (nz : f 0 ≠ 0) :
    ∃ p w, 0 < p ∧ p ≤ 8*t^2 ∧ Function.Periodic w p ∧
      (∀ j, w j < 10) ∧ (∀ j < t, w j = f (2*j)) ∧
      ∀ g, EvenSlots w g → ∀ r, 0 < r → 2*p ∣ r →
        (leftSet (20*t^2+1) g r).Nonempty := by
  obtain ⟨p,hp,bd,w,hw,per,e,rich⟩ := periodic_window t ht (fun i => f (2*i)) (fun _ => hf _)
  refine ⟨p,w,hp,bd,per,hw,e,?_⟩
  intro g hg r hr pr
  obtain ⟨a,ha⟩ := pr
  let n := p*a
  have rn : r = 2*n := by rw [ha,mul_assoc]
  obtain ⟨K,hK⟩ := wide (20*t^2+2*n+3)
  obtain ⟨k,hk,s,lo,hi,hit⟩ := rich (n+1) K
  have wide' := hK k hk
  have left : cut k+1 < 2*(headAt k+s) := by unfold headAt;omega
  have right : 2*(headAt k+s+n)+1 < cut (k+1) := by rw [add];unfold headAt;omega
  obtain ⟨i,_,o,len,eo,ej⟩ := lift left right (fun j => g (j-1)) (fun _ => hg.1 _)
  have guard : atW i (o+1+r) ≠ 0 := by
    rw [atW,show o+1+r=o+(2*n+1) by omega,ej _ (by omega),
        if_neg (by omega),hit _ (by omega),show (2*n+1)/2=n by omega]
    rw [show w n = w 0 from periodic_zero per a,e 0 ht]
    exact nz
  obtain ⟨l,ll,le⟩ := truncate (by omega) (by omega) guard
  refine left_exists (i:=l) (o:=o+1) (by unfold headAt at eo;omega) ll.symm ?_
  intro j hj
  rw [le _ (by omega),Nat.add_assoc,atW,ej _ (by omega)]
  split
  · simp
  · rw [hit _ (by omega),←hg.2,show 2*((1+j)/2)=j by omega]

/-- Select a fixed seed g[0,r) minimizing the finite set of allowed
contexts. The digit after the seed is automatically nonzero. -/
theorem even_seed {t : ℕ} (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10)
    (nz : f 0 ≠ 0) :
    ∃ p w r g, 0 < p ∧ p ≤ 8*t^2 ∧ Function.Periodic w p ∧
      2*p ∣ r ∧ t ≤ r ∧ EvenSlots w g ∧
      (∀ j < t, g j = f j) ∧ (leftSet (20*t^2+1) g r).Nonempty ∧
      ∀ h, EvenSlots w h → (∀ j < r, h j = g j) →
      ∀ n, r < n → 2*p ∣ n → leftSet (20*t^2+1) h n = leftSet (20*t^2+1) g r := by
  classical
  obtain ⟨p,w,hp,bd,per,hw,e,rich⟩ := free_units ht f hf nz
  let P (d : ℕ) := ∃ r g, 2*p ∣ r ∧ t ≤ r ∧ EvenSlots w g ∧
    (∀ j < t, g j = f j) ∧ (leftSet (20*t^2+1) g r).card = d
  have ex : ∃ d, P d := by
    let y (j : ℕ) := if j%2 = 0 then w (j/2) else f j
    refine ⟨_,2*p*t,y,dvd_mul_right _ _,Nat.le_mul_of_pos_left t (by omega),⟨?_,?_⟩,?_,rfl⟩
    · intro j
      unfold y
      split
      · exact hw _
      · exact hf j
    · intro j
      unfold y
      rw [if_pos (by omega),show 2*j/2=j by omega]
    · intro j hj
      unfold y
      split
      · rw [e _ (by omega),show 2*(j/2)=j by omega]
      · rfl
  obtain ⟨r,g,mult,rt,hg,copy,card⟩ := Nat.find_spec ex
  refine ⟨p,w,r,g,hp,bd,per,mult,rt,hg,copy,rich g hg r (by omega) mult,?_⟩
  intro h hh agree n ln nm
  obtain ⟨a,ha⟩ := mult
  have guard : h r ≠ 0 := by
    rw [ha,mul_assoc,hh.2,periodic_zero per a,e _ ht]
    exact nz
  apply Finset.eq_of_subset_of_card_le (left_subset _ (by omega) ln agree guard)
  rw [card]
  apply Nat.find_min' ex
  exact ⟨n,h,nm,by omega,hh,fun j hj => (agree j (by omega)).trans (copy j hj),rfl⟩
end
end Suffix303
#print axioms Suffix303.even_seed

namespace Suffix303
noncomputable section

/-- Decimal arithmetic for a whole decade of blocks. -/
theorem unit_digit (x : ℕ) (hx : 0 < x) (a : Fin 10) :
    word (10*x+a.val) = word x ++ [a.val] := by
  have h : Nat.digits 10 (10*x+a.val) = a.val :: Nat.digits 10 x := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : 10*x+a.val ≠ 0)]
    rw [show (10*x+a.val)%10=a.val by omega,show (10*x+a.val)/10=x by omega]
  rw [word,h,List.reverse_cons,word]

def node (b u : ℕ) (ds : List (Fin 10)) :=
  ds.foldl (fun x a => appendBlock (b+a.val) x) u

def chunk (b : ℕ) (ds : List (Fin 10)) :=
  ds.flatMap (fun a => word (b+a.val))

theorem concat_digits (b u : ℕ) (ds : List (Fin 10)) :
    word (node b u ds) = word u ++ chunk b ds := by
  induction ds generalizing u with
  | nil => simp [node,chunk]
  | cons a ds ih =>
    change word (node b (appendBlock (b+a.val) u) ds) = word u ++ _
    rw [ih,append_digits,List.append_assoc]
    rfl

theorem chunk_length {b L : ℕ} (len : ∀ a : Fin 10, (word (b+a.val)).length = L)
    (ds : List (Fin 10)) : (chunk b ds).length = L*ds.length := by
  induction ds with
  | nil => simp [chunk]
  | cons a ds ih =>
    change (word (b+a.val) ++ chunk b ds).length = _
    rw [List.length_append,len a,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem chunk_even {b L : ℕ} (len : ∀ a : Fin 10, (word (b+a.val)).length = L)
    {w : ℕ → ℕ} (per : Function.Periodic w (L/2)) (ev : L%2=0)
    (digs : ∀ a : Fin 10, ∀ j < L, j%2=0 → (word (b+a.val)).getD j 0 = w (j/2))
    (ds : List (Fin 10)) (j : ℕ) (hj : j < L*ds.length) (he : j%2=0) :
    (chunk b ds).getD j 0 = w (j/2) := by
  induction ds generalizing j with
  | nil => simp at hj
  | cons a ds ih =>
    change (word (b+a.val) ++ chunk b ds).getD j 0 = _
    by_cases small : j < L
    · rw [List.getD_append _ _ _ _ (by rw [len a];omega)]
      exact digs a j small he
    rw [List.getD_append_right _ _ _ _ (by rw [len a];omega),len a]
    rw [List.length_cons,Nat.mul_succ] at hj
    rw [ih _ (by omega) (by omega)]
    exact (show w ((j-L)/2+L/2) = w ((j-L)/2) from per _).symm.trans
      (congrArg w (by omega))

theorem chunk_image {b L u : ℕ} (len : ∀ a : Fin 10, (word (b+a.val)).length = L)
    (ds : List (Fin 10)) {h : ℕ → ℕ}
    (e : ∀ j < L*ds.length, (chunk b ds).getD j 0 = h j) :
    InImage (node b u ds) ↔ WithLeft u h (L*ds.length) := by
  have eq : chunk b ds = seg h (L*ds.length) := by
    apply List.ext_getElem (by rw [seglen,chunk_length len])
    intro j hj hj'
    rw [chunk_length len] at hj
    rw [←List.getD_eq_getElem _ 0 (by rw [chunk_length len];exact hj : j < (chunk b ds).length),
        ←List.getD_eq_getElem _ 0 hj',atSeg _ hj,e _ hj]
  rw [withLeft_iff,←eq,←concat_digits]
  constructor
  · rintro ⟨k,hk⟩;exact ⟨k,by rw [W,hk]⟩
  · rintro ⟨k,hk⟩
    have z := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) hk
    exact ⟨k,by simpa only [W,word,List.reverse_reverse,Nat.ofDigits_digits] using z⟩
end
end Suffix303

namespace Suffix303

theorem all_chunks {w g : ℕ → ℕ} {S b p r L : ℕ}
    (hg : EvenSlots w g) (per : Function.Periodic w p)
    (stable : ∀ h, EvenSlots w h → (∀ j < r, h j = g j) →
      ∀ n, r < n → 2*p ∣ n → leftSet S h n = leftSet S g r)
    (large : r < L) (div : 2*p ∣ L)
    (len : ∀ a : Fin 10, (word (b+a.val)).length = L)
    (agree : ∀ a : Fin 10, ∀ j < L-1, (word (b+a.val)).getD j 0 = g j)
    (ds : List (Fin 10)) (hn : ds ≠ []) {u : ℕ} (small : u < 10^S) :
    InImage (node b u ds) ↔ u ∈ leftSet S g r := by
  obtain ⟨q,hq⟩ := div
  have ev : L%2 = 0 := by rw [hq,mul_assoc];omega
  have period : Function.Periodic w (L/2) := by
    rw [hq,mul_assoc,show 2*(p*q)/2=p*q by omega]
    simpa only [smul_eq_mul,mul_comm] using per.nsmul q
  have digits (a : Fin 10) (j) (hj : j < L) (he : j%2=0) :
      (word (b+a.val)).getD j 0 = w (j/2) := by
    rw [agree a _ (by omega),←hg.2,show 2*(j/2)=j by omega]
  let h (j : ℕ) := if j%2 = 0 then w (j/2) else (chunk b ds).getD j 0
  have matchh (j) (hj : j < L*ds.length) : (chunk b ds).getD j 0 = h j := by
    unfold h
    split
    · exact chunk_even len period ev digits ds j hj (by assumption)
    · rfl
  have hh : EvenSlots w h := by
    constructor
    · intro j
      unfold h
      split
      · rw [←hg.2];exact hg.1 _
      by_cases hj : j < (chunk b ds).length
      · rw [List.getD_eq_getElem _ _ hj]
        have mem := List.getElem_mem (l:=chunk b ds) hj
        unfold chunk at mem
        obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp mem
        exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
      rw [List.getD_eq_default _ _ (by omega)]
      decide
    · intro j
      unfold h
      rw [if_pos (by omega),show 2*j/2 = j by omega]
  have nlen : L ≤ L*ds.length := Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil hn)
  have pref (j) (hj : j < r) : h j = g j := by
    rw [←matchh j (by omega)]
    cases ds with
    | nil => contradiction
    | cons a tail =>
      change (word (b+a.val) ++ chunk b tail).getD j 0 = _
      rw [List.getD_append _ _ _ _ (by rw [len a];omega)]
      exact agree a _ (by omega)
  have eq := stable h hh pref _ (large.trans_le nlen) (dvd_mul_of_dvd_left (show 2*p ∣ L from ⟨q,hq⟩) ds.length)
  rw [←eq,mem_leftSet,chunk_image len ds matchh]
  exact ⟨fun z => ⟨small,z⟩,fun z => z.2⟩

/-- If a number is missing, there are arbitrarily wide decades of ten
consecutive blocks. With a fixed positive starter every concatenation
occurs, while no smaller starter works even for one nonempty string. -/
theorem ten_obstruction {m : ℕ} (hm : 0 < m)
    (miss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ u : ℕ, 0 < u ∧ u < 10^(20*((word m).length+1)^2+1) ∧
      ∀ N : ℕ, ∃ b : ℕ, u < b ∧ 10 ∣ b ∧ N < (word b).length ∧
        ∀ ds : List (Fin 10), ds ≠ [] → IsLeast {x | InImage (node b x ds)} u := by
  let d := (word m).length
  let f (j : ℕ) := if j < d then (word m).getD j 0 else 1
  have hf (j) : f j < 10 := by
    unfold f
    split
    · exact word_bound _ _
    · decide
  have nz : f 0 ≠ 0 := by unfold f;rw [if_pos (headsize hm : 0 < d)];exact lead hm
  obtain ⟨p,w,r,g,hp,_,per,pr,hr,hg,e,ne,fixed⟩ := even_seed (Nat.succ_pos d) f hf nz
  let S := 20*(d+1)^2+1
  have no : 0 ∉ leftSet S g r := by
    intro h
    obtain ⟨_,k,lk,_,t⟩ := mem_leftSet.mp h
    simp only [word,Nat.digits_zero,List.reverse_nil,List.length_nil,Nat.zero_add] at lk t
    have lt : (word m).length < (W k).length := by change d < _;omega
    have fit : Fits (stream k) m := by
      apply compatible lt
      · intro j hj _
        change j < d at hj
        change (word m).getD j 0 = atW k j
        rw [t j (by omega),e j (by omega)]
        exact (if_pos hj).symm
      · intro _
        change atW k d ≠ 0
        rw [t d (by omega),e d (by omega)]
        simp [f]
    obtain ⟨i,hi,h⟩ := hit hm fit (shorter lt).le
    exact miss i hi h
  let u := (leftSet S g r).min' ne
  have mem : u ∈ leftSet S g r := Finset.min'_mem _ ne
  have bd := (mem_leftSet.mp mem).1
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro z;exact no (z ▸ mem))
  refine ⟨u,hu,bd,?_⟩
  intro N
  let L := 2*p*(r + S + N + 2)
  have LL : r+S+N+2 ≤ L := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*p)
  have gn : g 0 ≠ 0 := by rw [e _ (by omega)];exact nz
  obtain ⟨x,hx,lx,ex⟩ := large_word g ⟨hg.1,fun _ => gn⟩ (L-2)
  let b := 10*x
  have len (a : Fin 10) : (word (b+a.val)).length = L := by
    unfold b
    rw [unit_digit x hx a,List.length_append,lx,List.length_singleton];omega
  have agree (a : Fin 10) : ∀ j < L-1, (word (b+a.val)).getD j 0 = g j := by
    intro j hj
    unfold b
    rw [unit_digit x hx a,List.getD_append _ _ _ _ (by omega)]
    exact ex j (by omega)
  have lb : (word b).length = L := by simpa using len 0
  have lu : (word u).length ≤ S := by
    rw [word,List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide) _).mpr bd
  refine ⟨b,shorter (by omega),dvd_mul_right 10 x,by omega,?_⟩
  intro ds hds
  have test {x : ℕ} (hx : x < 10^S) := all_chunks hg per fixed (by omega : r < L) (dvd_mul_right _ _) len agree ds hds hx
  refine ⟨(test bd).mpr mem,?_⟩
  intro y hy
  by_contra! lt
  exact lt.not_ge (Finset.min'_le _ _ ((test (lt.trans bd)).mp hy))

theorem ten_iff : OMA.R_oeis_a303462_R1.H2 ↔
    ∀ u b : ℕ, 0 < u → u < b → 10 ∣ b →
      (∀ ds : List (Fin 10), ds ≠ [] → InImage (node b u ds)) →
      ∃ y < u, ∃ ds : List (Fin 10), ds ≠ [] ∧ InImage (node b y ds) := by
  constructor
  · intro full u b hu hb _ _
    obtain ⟨_|i,hi,e⟩ := full b (by omega)
    · omega
    exact ⟨0,hu,[0],by simp,i,by simp [node,appendBlock,e]⟩
  · intro down
    by_contra fail
    unfold OMA.R_oeis_a303462_R1.H2 at fail
    push Not at fail
    obtain ⟨m,hm,miss⟩ := fail
    obtain ⟨u,hu,_,all⟩ := ten_obstruction hm miss
    obtain ⟨b,hb,ten,_,ch⟩ := all 0
    obtain ⟨y,hy,ds,hds,e⟩ := down u b hu hb ten (fun ds hds => (ch ds hds).1)
    exact hy.not_ge ((ch ds hds).2 e)
end Suffix303
#print axioms Suffix303.ten_obstruction
#print axioms Suffix303.ten_iff
