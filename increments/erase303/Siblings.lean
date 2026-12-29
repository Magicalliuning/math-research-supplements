import Ten

/-!
# A timing dichotomy for missing words in the A303462 orbit

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Every extension of this prefix, provided the first new digit is nonzero,
occurs after u and after no smaller starter. -/
def Entire (u r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ n > r, ∀ h : ℕ → ℕ, (∀ j, h j < 10) → (∀ j < r, h j = g j) → h r ≠ 0 →
    IsLeast {x | WithLeft x h n} u

/-- Test for the true alignment after the starter in a longer term. -/
def Pins (u n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k, (word u).length+n < (W k).length →
    (∀ j < (word u).length, atW k j = (word u).getD j 0) →
    (∀ j ≤ n, j%2 ≠ 0 → atW k ((word u).length+j) = f j) →
    (cut k+(word u).length)%2 = 0

/-- If a guarded extension is absent, its relative odd positions (and
the next guard) exclude the wrong phase at every longer occurrence. -/
theorem pin {u n : ℕ} {h : ℕ → ℕ} (hu : 0 < u) (hd : ∀ j, h j < 10)
    (missing : ¬WithLeft u h n) :
    Pins u n (fun j => if j < n then h j else 1) := by
  let s := (word u).length
  have hs : 0 < s := headsize hu
  let f j := if j < s then (word u).getD j 0 else h (j-s)
  have ok : Supports 0 f := by
    constructor
    · intro j
      unfold f
      split
      · exact word_bound _ _
      exact hd _
    · intro _
      unfold f
      rw [if_pos hs]
      exact lead hu
  obtain ⟨x,hx,lx,e⟩ := large_word _ ok (s+n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s+n)] at lx e
  intro k len start odd
  by_contra ph
  change s+n < _ at len
  change (cut k+s)%2 ≠ 0 at ph
  have fit : Fits (stream k) x := by
    apply compatible (by omega)
    · rw [lx]
      intro j hj forced
      rw [e _ hj]
      by_cases a : j < s
      · exact (show f j = (word u).getD j 0 from if_pos a).trans (start _ a).symm
      · have l : j-s < n := by omega
        have val := odd (j-s) l.le (by omega)
        change atW k (s+(j-s)) = (if j-s < n then h (j-s) else 1) at val
        rw [Nat.add_sub_of_le (by omega : s ≤ j),if_pos l] at val
        exact (show f j = h (j-s) from if_neg a).trans val.symm
    · rw [lx]
      intro forced
      have val := odd n le_rfl (by omega)
      simp only [lt_self_iff_false, ↓reduceIte] at val
      exact ne_of_eq_of_ne val (by decide)
  obtain ⟨_|i,hi,he⟩ := hit hx fit (shorter (show (word x).length < (W k).length by omega)).le
  · omega
  apply missing
  refine ⟨i,by rw [W,he,lx],?_,?_⟩
  · intro j hj
    rw [atW,W,he,e _ (by unfold s;omega)]
    exact if_pos hj
  · intro j hj
    change (word (a (i+1))).getD (s+j) 0 = _
    rw [he,e _ (by omega)]
    simp [f]

/-- Either all guarded tails are possible, or a fixed longer seed enforces
the same alignment throughout the rest of the construction. -/
theorem refine_seed {u S p r : ℕ} {w g : ℕ → ℕ}
    (hu : 0 < u) (ub : u < 10^S)
    (hp : 0 < p) (rp : 0 < r) (hg : EvenSlots w g)
    (min : IsLeast (↑(leftSet S g r) : Set ℕ) u)
    (fixed : ∀ h, EvenSlots w h → (∀ j < r, h j = g j) →
      ∀ n, r < n → 2*p ∣ n → leftSet S h n = leftSet S g r) :
    Entire u r g ∨
      ∃ R G, r < R ∧ 2*p ∣ R ∧ EvenSlots w G ∧ (∀ j < r, G j = g j) ∧
        IsLeast (↑(leftSet S G R) : Set ℕ) u ∧
        (∀ h, EvenSlots w h → (∀ j < R, h j = G j) →
          ∀ n, R < n → 2*p ∣ n → leftSet S h n = leftSet S G R) ∧
        (∀ k, (word u).length+R < (W k).length →
          (∀ j < (word u).length, atW k j = (word u).getD j 0) →
          (∀ j < R, atW k ((word u).length+j) = G j) →
          (cut k+(word u).length)%2 = 0) := by
  by_cases all : ∀ n > r, ∀ h : ℕ → ℕ, (∀ j, h j < 10) → (∀ j < r, h j = g j) →
      h r ≠ 0 → WithLeft u h n
  · left
    intro n hn h hd e nz
    refine ⟨all n hn h hd e nz,?_⟩
    intro y hy
    by_contra! lt
    have hmem := mem_leftSet.mpr ⟨lt.trans ub,(show WithLeft y h n from hy)⟩
    exact lt.not_ge (min.2 (left_subset S rp hn e nz hmem))
  right
  push Not at all
  obtain ⟨n,hn,h,hd,e,_,miss⟩ := all
  let R := 2*p*(n+1)
  have big : n < R := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*p)
  let G (j : ℕ) := if j%2 = 0 then g j else if j < n then h j else 1
  have ge : ∀ j < r, G j = g j := by
    intro j hj
    unfold G
    rw [if_pos (by omega : j < n),e j hj]
    simp
  have gh : EvenSlots w G := by
    constructor
    · intro j
      unfold G
      split
      · exact hg.1 _
      split
      · exact hd _
      decide
    · intro j
      unfold G
      rw [if_pos (by omega),hg.2]
  have div : 2*p ∣ R := dvd_mul_right _ _
  have eq := fixed G gh ge R (by omega) div
  refine ⟨R,G,by omega,div,gh,ge,by rw [eq];exact min,?_,?_⟩
  · intro h' hh ha n' hn' dm
    rw [eq]
    exact fixed _ hh (fun j hj => (ha j (by omega)).trans (ge j hj)) _ (by omega) dm
  · intro k kl st sub
    apply pin hu hd miss k (by omega) st
    intro j hj odd
    rw [sub j (by omega)]
    exact if_neg odd
end
end Suffix303
#print axioms Suffix303.refine_seed

namespace Suffix303

/-- At an even endpoint the last position was free. The following guard
is unchanged, so every lower unit had to occur earlier. -/
theorem lower_unit {k x : ℕ} {d e : Fin 10} (hk : 3 ≤ k) (hx : 0 < x)
    (de : d < e) (ep : cut (k+1)%2 = 0) (val : a (k+1) = 10*x+e.val) :
    ∃ i < k, a (i+1) = 10*x+d.val := by
  have w : W k = word x ++ [e.val] := by rw [W,val,unit_digit _ hx]
  have l : (W k).length = (word x).length+1 := by rw [w];simp
  have ld : (word (10*x+d.val)).length = (W k).length := by
    rw [unit_digit x hx d,l];simp
  rw [add,l] at ep
  have fit : Fits (stream k) (10*x+d.val) := by
    have lk := strict_cap hk
    have hsim : SelfSimilar (stream k) := (good k).1.2.2
    apply (slot_iff hsim (show (word (10*x+d.val)).length < cut k by omega)).mpr
    have curr := (slot_iff hsim (m:=a (k+1)) lk).mp (step k).1.2.2
    constructor
    · rw [ld]
      intro j hj p
      have jp : (cut k+j)%2 = 0 := p
      have jl : j < (word x).length := by omega
      rw [←curr.1 j hj p]
      change (word (10*x+d.val)).getD j 0 = (W k).getD j 0
      rw [unit_digit x hx d,w,List.getD_append _ _ _ _ jl,List.getD_append _ _ _ _ jl]
    · rw [ld]
      exact curr.2
  have lt : 10*x+d.val < a (k+1) := by rw [val];omega
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (earlier (by omega) fit lt)
  have ik := hi
  rw [terms_length] at ik
  have y := terms_getD_eq_a (n:=i+1) (N:=k) (by omega) (by omega)
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,he] at y
  exact ⟨i,ik,y.symm⟩

def SiblingOrder (b u : ℕ) : Prop :=
  ∀ ds : List (Fin 10), ∀ d e : Fin 10, d < e → ∀ k,
    a (k+1) = node b u (ds ++ [e]) →
      ∃ i < k, a (i+1) = node b u (ds ++ [d])

theorem ordered_units {x u : ℕ} (hx : 0 < x)
    (phase : ∀ ds : List (Fin 10), ds ≠ [] → ∀ k, a (k+1) = node (10*x) u ds →
      3 ≤ k ∧ cut (k+1)%2 = 0) : SiblingOrder (10*x) u := by
  intro ds d e de k eq
  obtain ⟨hk,pe⟩ := phase _ (by simp) _ eq
  let y := 10^(word x).length * node (10*x) u ds + x
  have hp : 0 < y := by unfold y;omega
  have aeq (c : Fin 10) : node (10*x) u (ds ++ [c]) = 10*y+c.val := by
    unfold node
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,appendBlock,unit_digit x hx c,
      List.length_append,List.length_singleton,pow_succ]
    unfold y node
    ring
  rw [aeq e] at eq
  rw [aeq d]
  exact lower_unit hk hp de pe eq
end Suffix303
#print axioms Suffix303.ordered_units

namespace Suffix303

def EvenTree (b u : ℕ) : Prop :=
  ∀ ds : List (Fin 10), ds ≠ [] → ∀ k, a (k+1) = node b u ds →
    3 ≤ k ∧ (cut k + (word u).length)%2 = 0 ∧ cut (k+1)%2 = 0

theorem build_sorted {u S p r : ℕ} {w g : ℕ → ℕ}
    (ub : u < 10^S) (per : Function.Periodic w p)
    (hp : 0 < p) (rp : 0 < r) (hg : EvenSlots w g)
    (gn : g 0 ≠ 0) (min : IsLeast (↑(leftSet S g r) : Set ℕ) u)
    (fixed : ∀ h, EvenSlots w h → (∀ j < r, h j = g j) →
      ∀ n, r < n → 2*p ∣ n → leftSet S h n = leftSet S g r)
    (pins : ∀ k, (word u).length+r < (W k).length →
          (∀ j < (word u).length, atW k j = (word u).getD j 0) →
          (∀ j < r, atW k ((word u).length+j) = g j) →
          (cut k+(word u).length)%2 = 0) (N : ℕ) :
    ∃ b, u < b ∧ 10 ∣ b ∧ N < (word b).length ∧
      EvenTree b u ∧ SiblingOrder b u ∧
      ∀ ds : List (Fin 10), ds ≠ [] → IsLeast {x | InImage (node b x ds)} u := by
  let L := 2*p*(r + S + N + cut 3 + 2)
  have LL : r+S+N+cut 3+2 ≤ L := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*p)
  have ev : L%2 = 0 := by unfold L;rw [mul_assoc];omega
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
    exact (Nat.digits_length_le_iff (by decide) _).mpr ub
  have phase : EvenTree b u := by
    rintro (_|⟨d,ds⟩) h k eq
    · contradiction
    have lay : W k = word u ++ (word (b+d.val) ++ chunk b ds) := by
      rw [W,eq,concat_digits];rfl
    have l : (W k).length = (word u).length + (L + L*ds.length) := by
      rw [lay,List.length_append,List.length_append,len d,chunk_length len]
    have late : 3 ≤ k := by
      by_contra! early
      have v := mono.monotone (show k+1 ≤ 3 by omega)
      rw [add] at v
      omega
    have e := pins k (by omega) (by
      intro j hj;rw [atW,lay,List.getD_append _ _ _ _ hj]) (by
      intro j hj
      rw [atW,lay,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,
        List.getD_append _ _ _ _ (by rw [len d];omega),agree _ _ (by omega)])
    have e' : (L*ds.length)%2=0 := by rw [Nat.mul_mod,ev];simp
    exact ⟨late,e,by rw [add,l];omega⟩
  refine ⟨b,shorter (by omega),dvd_mul_right 10 x,by omega,phase,
    ordered_units hx (fun ds hd k h => ⟨(phase ds hd k h).1,(phase ds hd k h).2.2⟩),?_⟩
  intro ds hds
  have test {x : ℕ} (hx : x < 10^S) :=
    all_chunks hg per fixed (by omega : r < L) (dvd_mul_right _ _) len agree ds hds hx
  refine ⟨(test ub).mpr min.1,?_⟩
  intro y hy
  by_contra! lt
  exact lt.not_ge (min.2 ((test (lt.trans ub)).mp hy))

/-- In a counterexample either a guarded cylinder is full at its least
starter, or there are arbitrarily wide ten-block trees at one alignment,
with every sibling group appearing in increasing order of the unit. -/
theorem timing_obstruction {m : ℕ} (hm : 0 < m)
    (miss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ u : ℕ, 0 < u ∧ u < 10^(20*((word m).length+1)^2+1) ∧
      ((∃ r g, (word m).length < r ∧ (∀ j, g j < 10) ∧
         (∀ j < (word m).length, g j = (word m).getD j 0) ∧
         g (word m).length = 1 ∧ Entire u r g) ∨
       ∀ N : ℕ, ∃ b, u < b ∧ 10 ∣ b ∧ N < (word b).length ∧
         EvenTree b u ∧ SiblingOrder b u ∧
         ∀ ds : List (Fin 10), ds ≠ [] → IsLeast {x | InImage (node b x ds)} u) := by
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
  have least : IsLeast (↑(leftSet S g r) : Set ℕ) u :=
    ⟨mem, fun y hy => Finset.min'_le _ _ hy⟩
  rcases refine_seed hu bd hp (by omega : 0 < r) hg least fixed with
    fll|⟨R,G,gt,_,GH,agree,min',st,pin'⟩
  · left
    refine ⟨r,g,hr,hg.1,fun j hj => (e _ (by change j < d at hj;omega)).trans (if_pos hj),?_⟩
    exact ⟨(e d (by omega)).trans (if_neg (by omega)),fll⟩
  right
  have gn : G 0 ≠ 0 := by rw [agree 0 (by omega),e _ (by omega)];exact nz
  exact build_sorted bd per hp (by omega) GH gn min' st pin'

end Suffix303
#print axioms Suffix303.timing_obstruction
