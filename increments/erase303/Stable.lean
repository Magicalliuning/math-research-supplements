import Least

/-!
# Stable left contexts under long right extensions

Liuning Peng (Magicalliuning), with OpenAI Codex.
The length bound for the left context depends only on the initial pattern.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- The coefficient word has *fixed* period independently of the length to
which we ask to see it at bounded distance from a real projected head. -/
theorem periodic_window (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ p, 0 < p ∧ p ≤ 8*t^2 ∧ ∃ w : ℕ → ℕ, (∀ j, w j < 10) ∧
      (∀ j, w (j+p) = w j) ∧ (∀ j < t, w j = f j) ∧
      ∀ r B, ∃ k ≥ B, ∃ s, 2 ≤ s ∧ s ≤ 10*t^2 ∧
        ∀ j < r, D (headAt k+s+j) = w j := by
  let b := Nat.log 2 t + 1
  have hb : 0 < b := by unfold b;omega
  have hA : t ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have ha : 2^b ≤ 2*t := by
    unfold b
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 ht.ne')
  have ha' : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have pe := per_val b
  have pos : 0 < period b := by nlinarith
  have bd : period b + 2^b ≤ 10*t^2 := by nlinarith [Nat.mul_le_mul ha ha]
  obtain ⟨w,hw,hd,hp,copy⟩ := marker hb hA f hf
  refine ⟨period b,pos,by nlinarith [Nat.mul_le_mul ha ha],fun j => w (2^b+j),
    fun _ => hw _,?_,copy,?_⟩
  · intro j
    exact hp _ _ (by rw [←Nat.add_assoc];exact Nat.add_mod_right _ _)
  intro r B
  obtain ⟨k,hk,_,⟨u,rfl⟩,e⟩ := projected (shifts pos hw hd hp) B (period b+2^b+r)
  let s := period b + 2^b - u % period b
  have hrem := Nat.mod_lt u pos
  have lo : 2 ≤ s := by unfold s;omega
  have hi : s ≤ period b + 2^b := by unfold s;omega
  have same : u+s ≡ 2^b [MOD period b] := by
    have h : u ≡ u % period b [MOD period b] := (Nat.mod_mod _ _).symm
    apply (h.add (Nat.ModEq.refl s)).trans
    rw [show u % period b + s = period b + 2^b by unfold s;omega,Nat.add_comm]
    exact Nat.add_mod_right _ _
  refine ⟨k,hk,s,lo,hi.trans bd,?_⟩
  intro j hj
  rw [Nat.add_assoc,e _ (by omega)]
  change w (u+(s+j)) = w (2^b+j)
  rw [←Nat.add_assoc,hp _ _ (same.add (Nat.ModEq.refl j))]

/-- Context 0 is the empty string. Other contexts are ordinary decimal numerals. -/
def WithLeft (u : ℕ) (g : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ k, (W k).length = (word u).length + r ∧
    (∀ j < (word u).length, atW k j = (word u).getD j 0) ∧
    ∀ j < r, atW k ((word u).length+j) = g j

open Classical in
def leftSet (S : ℕ) (g : ℕ → ℕ) (r : ℕ) :=
  (Finset.range (10^S)).filter fun u => WithLeft u g r

@[simp] theorem mem_leftSet {S u r : ℕ} {g : ℕ → ℕ} :
    u ∈ leftSet S g r ↔ u < 10^S ∧ WithLeft u g r := by
  classical
  simp only [leftSet,Finset.mem_filter,Finset.mem_range]

theorem left_exists {i o S r : ℕ} {g : ℕ → ℕ} (bound : o ≤ S)
    (len : o+r = (W i).length) (tail : ∀ j < r, atW i (o+j) = g j) :
    (leftSet S g r).Nonempty := by
  have ex : ∃ u, (word u).length = o ∧ ∀ j < o, atW i j = (word u).getD j 0 := by
    cases o with
    | zero => exact ⟨0,by simp [word],by simp⟩
    | succ o =>
      have ok : Supports 0 (atW i) := ⟨fun _ => word_bound _ _,fun _ => lead (step i).1.1⟩
      obtain ⟨u,_,hu,e⟩ := large_word _ ok o
      exact ⟨u,hu,fun j hj => (e j hj).symm⟩
  obtain ⟨u,hu,he⟩ := ex
  refine ⟨u,mem_leftSet.mpr ⟨?_,i,?_⟩⟩
  · apply (Nat.digits_length_le_iff (by decide) u).mp
    simpa only [word,List.length_reverse] using hu.le.trans bound
  · rw [hu]
    exact ⟨len.symm,he,tail⟩

theorem truncate {k d : ℕ} (hd : 0 < d) (hl : d < (W k).length)
    (guard : atW k d ≠ 0) :
    ∃ i, (W i).length = d ∧ ∀ j < d, atW i j = atW k j := by
  have ok : Supports 0 (atW k) := ⟨fun _ => word_bound _ _,fun _ => lead (step k).1.1⟩
  obtain ⟨x,hx,lx,wx⟩ := large_word _ ok (d-1)
  rw [Nat.sub_add_cancel hd] at lx wx
  have short : (word x).length < (W k).length := lx.trans_lt hl
  have fit : Fits (stream k) x := by
    apply compatible short
    · rw [lx]; exact fun j hj _ => wx j hj
    · rw [lx];exact fun _ => guard
  obtain ⟨_|i,hi,eq⟩ := hit hx fit (shorter short).le
  · omega
  refine ⟨i,by rw [W,eq,lx],?_⟩
  intro j hj
  rw [atW,W,eq]
  exact wx j hj

theorem left_subset {g h : ℕ → ℕ} {r n : ℕ} (S : ℕ) (pos : 0 < r) (lt : r < n)
    (agree : ∀ j < r, h j = g j) (guard : h r ≠ 0) :
    leftSet S h n ⊆ leftSet S g r := by
  intro u hu
  obtain ⟨lim,k,len,pre,e⟩ := mem_leftSet.mp hu
  obtain ⟨i,hi,he⟩ := truncate (k:=k) (d:=(word u).length+r)
    (by omega) (by omega) (by rw [e r lt];exact guard)
  refine mem_leftSet.mpr ⟨lim,i,hi,fun j hj => (he _ (by omega)).trans (pre j hj),?_⟩
  intro j hj
  exact (he _ (by omega)).trans ((e _ (by omega)).trans (agree _ hj))

/-- The fixed relative odd positions admit all choices of the remaining
digits, at *every* positive even width. -/
def Stripe (w g : ℕ → ℕ) : Prop :=
  (∀ j, g j < 10) ∧ ∀ j : ℕ, g (2*j+1) = w j

theorem fixed_stripe (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ p, 0 < p ∧ p ≤ 8*t^2 ∧ ∃ w : ℕ → ℕ, (∀ j, w j < 10) ∧
      (∀ j, w (j+p) = w j) ∧ (∀ j < t, w j = f (2*j+1)) ∧
      ∀ g, Stripe w g → ∀ n, (leftSet (20*t^2) g (2*n+2)).Nonempty := by
  obtain ⟨p,hp,pb,w,hw,per,copy,hitw⟩ := periodic_window t ht (fun j => f (2*j+1)) (fun _ => hf _)
  refine ⟨p,hp,pb,w,hw,per,copy,?_⟩
  intro g hg n
  obtain ⟨K,hK⟩ := wide (20*t^2+2*n+3)
  obtain ⟨k,hk,s,lo,hi,e⟩ := hitw (n+1) K
  have wide' := hK k hk
  have left : cut k+1 < 2*(headAt k+s) := by unfold headAt;omega
  have right : 2*(headAt k+s+n)+1 < cut (k+1) := by rw [add];unfold headAt;omega
  obtain ⟨i,_,o,hw',eo,ej⟩ := lift left right g hg.1
  apply left_exists (i:=i) (o:=o) (by unfold headAt at eo;omega) hw'
  intro j hj
  rw [atW,ej j hj]
  split
  · rfl
  · rw [e _ (by omega),←hg.2,show 2*(j/2)+1 = j by omega]

end
end Suffix303
#print axioms Suffix303.fixed_stripe
#print axioms Suffix303.left_subset

namespace Suffix303

/-- A single finite context set survives *every* longer compatible word
once a suitable finite seed has been selected. -/
theorem stabilize {t : ℕ} (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10)
    (S : ℕ) (big : 20*t^2 ≤ S) :
    ∃ p w r v, 0 < p ∧ p ≤ 8*t^2 ∧ Function.Periodic w p ∧
      2*p ∣ r ∧ t ≤ r ∧ Function.Periodic v r ∧ Stripe w v ∧
      (∀ j < t, v j = f j) ∧ (leftSet S v r).Nonempty ∧
      ∀ h, Stripe w h → (∀ j < r, h j = v j) → h r ≠ 0 →
      ∀ n, r < n → 2*p ∣ n → leftSet S h n = leftSet S v r := by
  classical
  obtain ⟨p,hp,pb,w,hw,per,e,rich⟩ := fixed_stripe t ht f hf
  let P (d : ℕ) := ∃ r g, 2*p ∣ r ∧ t ≤ r ∧ Stripe w g ∧
    (∀ j < t, g j = f j) ∧ (leftSet S g r).card = d
  have ex : ∃ d, P d := by
    let y (j : ℕ) := if j%2 = 0 then f j else w (j/2)
    refine ⟨_,2*p*t,y,dvd_mul_right _ _,Nat.le_mul_of_pos_left t (by omega),⟨?_,?_⟩,?_,rfl⟩
    · intro j
      unfold y
      split
      · exact hf j
      · exact hw _
    · intro j
      unfold y
      rw [if_neg (by omega),show (2*j+1)/2 = j by omega]
    · intro j hj
      unfold y
      split
      · rfl
      · rw [e _ (by omega),show 2*(j/2)+1=j by omega]
  obtain ⟨r,g,mult,rt,hg,copy,card⟩ := Nat.find_spec ex
  have rp : 0 < r := by omega
  obtain ⟨a,ha⟩ := mult
  have r2 : r = 2*(p*a) := by rw [ha,mul_assoc]
  have ev : r%2 = 0 := by omega
  have wa : Function.Periodic w (p*a) := by
    have h : Function.Periodic w p := per
    simpa only [smul_eq_mul,mul_comm] using h.nsmul a
  let v (j : ℕ) := if j%2 = 0 then g (j%r) else w (j/2)
  have vg (j : ℕ) (hj : j < r) : v j = g j := by
    unfold v
    split
    · rw [Nat.mod_eq_of_lt hj]
    · rw [←hg.2,show 2*(j/2)+1=j by omega]
  have vr : Function.Periodic v r := by
    intro j
    unfold v
    rw [show (j+r)%2=j%2 by omega,Nat.add_mod_right,
        show (j+r)/2=j/2+p*a by omega,wa _]
  have stripe : Stripe w v := by
    constructor
    · intro j
      unfold v
      split
      · exact hg.1 _
      · exact hw _
    · intro j
      unfold v
      rw [if_neg (by omega),show (2*j+1)/2=j by omega]
  have same : leftSet S v r = leftSet S g r := by
    ext u
    simp only [mem_leftSet,WithLeft]
    constructor
    · rintro ⟨b,k,l,z,h⟩
      exact ⟨b,k,l,z,fun j hj => (h j hj).trans (vg j hj)⟩
    · rintro ⟨b,k,l,z,h⟩
      exact ⟨b,k,l,z,fun j hj => (h j hj).trans (vg j hj).symm⟩
  refine ⟨p,w,r,v,hp,pb,per,⟨a,ha⟩,rt,vr,stripe,
    fun j hj => (vg j (hj.trans_le rt)).trans (copy j hj),?_,?_⟩
  · have h := rich v stripe (r/2-1)
    rw [show 2*(r/2-1)+2=r by omega] at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨bd,wit⟩ := mem_leftSet.mp hu
    exact ⟨u,mem_leftSet.mpr ⟨bd.trans_le (Nat.pow_le_pow_right (by decide) big),wit⟩⟩
  intro h hh agree hz n ln nm
  apply Finset.eq_of_subset_of_card_le (left_subset S rp ln agree hz)
  rw [same,card]
  apply Nat.find_min' ex
  exact ⟨n,h,nm,by omega,hh,fun j hj =>
    (agree j (by omega)).trans ((vg j (by omega)).trans (copy j hj)),rfl⟩

/-- A missing value creates an infinite periodic branch with a fixed
shortest left context, even under arbitrary changes on alternating
digits of the added blocks (the first added digit must stay nonzero). -/
theorem constant_obstruction {m : ℕ} (hm : 0 < m)
    (miss : ∀ i, 1 ≤ i → a i ≠ m)
    (S : ℕ) (big : 20*((word m).length+1)^2 ≤ S) :
    ∃ r v u, (word m).length < r ∧ Function.Periodic v r ∧
      (∀ j, v j < 10) ∧ (∀ j < (word m).length, v j = (word m).getD j 0) ∧
      v (word m).length = 1 ∧ 0 < u ∧ u < 10^S ∧
      (∀ n : ℕ, 0 < n → IsLeast {a | WithLeft a v (r*n)} u) ∧
      ∀ h : ℕ → ℕ, (∀ j, h j < 10) → (∀ j < r, h j = v j) →
        (∀ j, h (2*j+1) = v (2*j+1)) → h r ≠ 0 →
        ∀ n : ℕ, 1 < n → leftSet S h (r*n) = leftSet S v r := by
  let d := (word m).length
  let f j := if j < d then (word m).getD j 0 else 1
  have hf (j) : f j < 10 := by
    unfold f
    split
    · exact word_bound _ _
    · decide
  obtain ⟨p,w,r,v,hp,_,_,pr,hr,per,hv,e,ne,stableSet⟩ :=
    stabilize (Nat.succ_pos d) f hf S big
  have first (j) (hj : j < d) : v j = (word m).getD j 0 :=
    (e j (by omega)).trans (if_pos hj)
  have one : v d = 1 := (e d (by omega)).trans (if_neg (by omega))
  have zero : v 0 ≠ 0 := (first 0 (headsize hm)).symm ▸ lead hm
  have no : 0 ∉ leftSet S v r := by
    intro h
    obtain ⟨_,k,lk,_,t⟩ := mem_leftSet.mp h
    simp only [word, Nat.digits_zero, List.reverse_nil,List.length_nil,Nat.zero_add] at lk t
    have lt : (word m).length < (W k).length := by change d < _;omega
    have fit : Fits (stream k) m := by
      apply compatible lt
      · intro j hj _
        exact ((t _ (by change j < d at hj;omega)).trans (first _ hj)).symm
      · intro _
        change atW k d ≠ 0
        rw [t d (by omega),one];decide
    obtain ⟨i,hi,h⟩ := hit hm fit (shorter lt).le
    exact miss i hi h
  let u := (leftSet S v r).min' ne
  have mem : u ∈ leftSet S v r := Finset.min'_mem _ ne
  have bd := (mem_leftSet.mp mem).1
  have up : 0 < u := Nat.pos_of_ne_zero (by intro z;exact no (z ▸ mem))
  have rp : 0 < r := by omega
  have same (n : ℕ) (hn : 0 < n) : leftSet S v (r*n) = leftSet S v r := by
    rcases (show 1 ≤ n from hn).eq_or_lt with h|h
    · rw [←h,mul_one]
    · have nz : v r ≠ 0 := by simpa using (show v (0+r) ≠ 0 by rw [per 0];exact zero)
      exact stableSet v hv (fun _ _ => rfl) nz _ (by nlinarith) (dvd_mul_of_dvd_left pr _)
  refine ⟨r,v,u,hr,per,hv.1,first,one,up,bd,?_,?_⟩
  · intro n hn
    constructor
    · exact (mem_leftSet.mp (by rw [same n hn];exact mem : u ∈ leftSet S v (r*n))).2
    intro a ha
    by_cases b : a < 10^S
    · have m' := mem_leftSet.mpr (And.intro b (show WithLeft a v (r*n) from ha))
      rw [same n hn] at m'
      exact Finset.min'_le _ _ m'
    · omega
  · intro h hd he odd nz n hn
    exact stableSet h ⟨hd,fun j => (odd j).trans (hv.2 j)⟩ he nz _
      (by nlinarith) (dvd_mul_of_dvd_left pr _)
end Suffix303
#print axioms Suffix303.stabilize
#print axioms Suffix303.constant_obstruction
