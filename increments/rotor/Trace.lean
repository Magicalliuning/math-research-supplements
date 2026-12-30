import OddChecks

/-!
# Local traces of the rotor profile
Liuning Peng (Magicalliuning) with OpenAI Codex (GPT-6).
We extend @kamn's dipole identity (PR 188176) to every compact signed
balance solution, using the already checked boundary-current comparison.
-/

noncomputable section
namespace RotorTrace
open OMA.S_oeis_a402155 RotorHarmonic RotorDipoleTransfer RotorCycles RotorSpectrum Finset

def out (z : ZTable) (d : ℤ) (v : Site) : ℝ := (((z v+d)/4 : ℤ):ℝ)

def debit (z : ZTable) (h : Site → ℝ) (d : ℤ) (a v : Site) :=
  out z d (v-a) * h v

def credit (z : ZTable) (h : Site → ℝ) (d : ℤ) (a v : Site) :=
  out z d v * h (v+a)

lemma shift_sums {z : ZTable} (hz : small z) (h : Site → ℝ)
    (d : ℤ) (hd : 0 ≤ d ∧ d < 4) (a : Site) :
    Summable (debit z h d a) ∧ Summable (credit z h d a) ∧
    (∑' v, debit z h d a v) = ∑' v, credit z h d a v := by
  obtain ⟨F,hF⟩ := hz
  have z0 (v : Site) (hv : v ∉ F) : out z d v = 0 := by
    have e : z v = 0 := by by_contra ne;exact hv (hF _ ne)
    simp [out,e,show d/4=0 by omega]
  refine ⟨summable_of_ne_finset_zero (s:=F.image (fun v => v+a)) ?_,
    summable_of_ne_finset_zero (s:=F) ?_,?_⟩
  · intro v hv
    have e : v-a ∉ F := fun g => hv (mem_image.mpr ⟨v-a,g,sub_add_cancel _ _⟩)
    simp only [debit,z0 _ e,zero_mul]
  · intro v hv
    simp only [credit,z0 _ hv,zero_mul]
  · rw [← (Equiv.addRight a).tsum_eq (debit z h d a)]
    simp [debit,credit]

def delta (z : ZTable) (h : Site → ℝ) (v : Site) :=
  credit z h 3 (0,-1) v + credit z h 2 (1,0) v +
  credit z h 1 (0,1) v + credit z h 0 (-1,0) v - (z v:ℝ)*h v

lemma transport {z : ZTable} (hz : small z) (h : Site → ℝ) :
    (∑' v : Site, ((ZA z v.1 v.2:ℝ)-(z v:ℝ))*h v) = ∑' v : Site, delta z h v := by
  obtain ⟨a,b,e⟩ := shift_sums hz h 3 (by decide) (0,-1)
  obtain ⟨c,d,f⟩ := shift_sums hz h 2 (by decide) (1,0)
  obtain ⟨g,i,j⟩ := shift_sums hz h 1 (by decide) (0,1)
  obtain ⟨k,l,m⟩ := shift_sums hz h 0 (by decide) (-1,0)
  obtain ⟨F,hF⟩ := hz
  have sm : Summable (fun v => (z v:ℝ)*h v) := by
    refine summable_of_ne_finset_zero (s:=F) ?_
    intro v hv
    have q : z v = 0 := by by_contra ne;exact hv (hF _ ne)
    simp [q]
  have eq : (fun v : Site => ((ZA z v.1 v.2:ℝ)-(z v:ℝ))*h v) =
      (fun v => debit z h 3 (0,-1) v + debit z h 2 (1,0) v +
        debit z h 1 (0,1) v + debit z h 0 (-1,0) v - (z v:ℝ)*h v) := by
    funext v
    rcases v with ⟨x,y⟩
    simp [ZA,debit,out,Prod.mk_sub_mk,add_mul,sub_mul]
  rw [eq]
  unfold delta
  rw [(((a.add c).add g).add k).tsum_sub sm, ((a.add c).add g).tsum_add k,
      (a.add c).tsum_add g,a.tsum_add c,(((b.add d).add i).add l).tsum_sub sm,
      ((b.add d).add i).tsum_add l,(b.add d).tsum_add i,b.tsum_add d,e,f,j,m]

lemma delta_eq_gain {n : ℕ} {z : ZTable} (hz : Balanced n z) {i : ℤ} (w : Witness i)
    (v : Site) :
    delta z w.potential v = gain w.potential v (z v % 4).toNat := by
  by_cases hp : 0 < v.2
  · have h := w.harmonic v hp
    simp [gain,sum_range_succ,dir] at h
    have m : z v % 4 = 0 ∨ z v % 4 = 1 ∨ z v % 4 = 2 ∨ z v % 4 = 3 := by omega
    have q := congrArg (fun a : ℤ => (a:ℝ)) (Int.emod_add_mul_ediv (z v) 4)
    rcases m with e|e|e|e
    all_goals
      have s : (z v + 3)/4 = z v / 4 + (if z v % 4 ≥ 1 then 1 else 0) := by split <;> omega
      have t : (z v + 2)/4 = z v / 4 + (if z v % 4 ≥ 2 then 1 else 0) := by split <;> omega
      have u : (z v + 1)/4 = z v / 4 + (if z v % 4 ≥ 3 then 1 else 0) := by split <;> omega
      simp [e,delta,credit,out,gain,sum_range_succ,dir,s,t,u] at q ⊢
      rw [← q]
      linear_combination ((z v / 4 : ℤ):ℝ)*h
  · have h := hz.2.1 v (not_lt.mp hp)
    norm_num [delta,credit,out,h,gain]

lemma test_value {n : ℕ} {z : ZTable} (hz : Balanced n z) {i : ℤ} (w : Witness i)
    (v : Site) :
    ((ZA z v.1 v.2:ℝ)-(z v:ℝ))*w.potential v =
    (if v=(i,0) then (c n i:ℝ) else 0) - (if v=(0,0) then (c n 0:ℝ) else 0)
      - (if v=(0,1) then n*(q i-q 0) else 0) := by
  rcases v with ⟨x,y⟩
  rcases lt_trichotomy 0 y with hy|hy|hy
  · rw [hz.2.2 x y hy,injection,Int.cast_add]
    by_cases hs : (x,y) = ((0,1):Site)
    · have ex : x=0 := congrArg Prod.fst hs
      have ey : y=1 := congrArg Prod.snd hs
      subst x; subst y
      simp [w.source]
    · simp only [Prod.mk.injEq] at hs
      simp [hs,show y ≠ 0 by omega]
  · subst y
    rw [prefix_out hz,hz.2.1 _ (show (0:ℤ) ≤ 0 by omega),w.floor]
    simp only [Int.cast_natCast,Int.cast_zero,sub_zero,siteIndicator,Prod.mk.injEq,
      and_true,and_false,Int.zero_ne_one,ite_false]
    split_ifs <;> simp_all
  · have below (a b : ℤ) (hb : b ≤ 0) : z (a,b) = 0 := hz.2.1 _ hb
    have empty : ZA z x y = 0 := by
      rw [ZA,below x (y+1) (by omega),below (x-1) y hy.le,
        below x (y-1) (by omega),below (x+1) y hy.le]
      decide
    simp [empty,below x y hy.le,show y ≠ 0 by omega,show y ≠ 1 by omega]

theorem trace {n : ℕ} {z : ZTable} (hz : Balanced n z) {i : ℤ} (w : Witness i) :
    diff n i = ∑' v : Site, gain w.potential v (z v%4).toNat := by
  have a := transport hz.1 w.potential
  simp only [test_value hz w,delta_eq_gain hz w] at a
  have eq := ((hasSum_ite_eq ((i,0):Site) (c n i:ℝ)).sub
    (hasSum_ite_eq ((0,0):Site) (c n 0:ℝ))).sub
    (hasSum_ite_eq ((0,1):Site) ((n:ℝ)*(q i-q 0)))
  rw [eq.tsum_eq] at a
  unfold diff
  linarith

end RotorTrace
end
#print axioms RotorTrace.trace
