import ThickFlow

/-!
# Complete rooted families of simultaneous failures in A301743
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Question: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.

Compare the propagation mechanism of the A303462 project, especially
https://github.com/Magicalliuning/math-research-supplements/blob/ba4ae7867d26322d83a58e10821c0294d857f403/increments/erase303/Propagation.lean
Here the parent is minimal among ordinary prefixes, so a zero first
digit in the appended block does not prevent lifting the obstruction.
-/

namespace Sum301
open OMA.S_oeis_a301743

theorem propagate_stuck {P Q : ℕ → Prop} (closed : ∀ x, P x → P (x/10))
    (sub : ∀ x, Q x → P x) {u : ℕ} (stuck : Stuck P u)
    {t z : ℕ} (hz : z < 10^t) (inQ : Q (10^t*u+z)) :
    Stuck Q (10^t*u+z) := by
  obtain ⟨d,hp,lo,hi,none⟩ := stuck
  have pow : 0 < 10^t := by positivity
  have xmod : (10^t*u+z)%10^t=z := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
  have xdiv : (10^t*u+z)/10^t=u := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ pow,Nat.div_eq_of_lt hz,Nat.zero_add]
  refine ⟨d+t,inQ,?_,?_,?_⟩
  · rw [Nat.add_comm d t,pow_add]
    exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_right _ _)
  · rw [show d+t+1=t+(d+1) by omega,pow_add]
    have e := Nat.mul_le_mul_left (10^t) (show u+1 ≤ 10^(d+1) from hi)
    rw [Nat.mul_succ] at e;omega
  intro y hy he hq
  have hy' : y % 10^t = z := by
    have dvd := Nat.pow_dvd_pow 10 (show t ≤ d+t by omega)
    rw [←Nat.mod_mod_of_dvd y dvd,he,Nat.mod_mod_of_dvd _ dvd,xmod]
  have small : y / 10^t < u := by
    by_contra! h
    have hx := Nat.mul_le_mul_left (10^t) h
    have q := Nat.mod_add_div y (10^t)
    rw [hy'] at q
    omega
  have match' : (y/10^t)%10^d = u%10^d := by
    have hv := congrArg (fun x : ℕ => x/10^t) he
    change y%10^(d+t)/10^t = (10^t*u+z)%10^(d+t)/10^t at hv
    rwa [pow_add,Nat.mod_mul_left_div_self,Nat.mod_mul_left_div_self,xdiv] at hv
  exact none _ small match' (strip P closed (sub _ hq) t)

def ObstructionTree (a : ℕ → ℕ) (k p : ℕ) : Prop :=
  Complete a k p ∧ ∀ Q, Between a Q → ∀ t ≤ k, ∀ z < 10^t, Stuck Q (10^t*p+z)

theorem all_prefixes (a : ℕ → ℕ) : Between a (Prefixes a 0) := by
  refine ⟨⟨0,le_rfl,by simp⟩,fun i => ⟨i,Nat.zero_le _,⟨[],by simp⟩⟩,?_⟩
  rintro x ⟨i,_,h⟩
  exact ⟨i,h⟩

theorem clear_seed {a : ℕ → ℕ} {x : ℕ} (hx : 0 < x)
    (h : Prefixes a 0 (10^((Finset.range 12).sup a)*x)) : Prefixes a 12 x := by
  let H := (Finset.range 12).sup a
  obtain ⟨i,_,v,hv⟩ := h
  have big : 12 ≤ i := by
    by_contra! bad
    have u : a i ≤ H := Finset.le_sup (f:=a) (Finset.mem_range.mpr bad)
    have w := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) hv
    simp only [List.reverse_append,List.reverse_reverse,Nat.ofDigits_append,
      Nat.ofDigits_digits,List.length_reverse] at w
    have h1 : H < 10^H*x := (Nat.lt_pow_self (by decide : 1 < 10)).trans_le
      (Nat.le_mul_of_pos_right _ hx)
    have h2 := Nat.le_mul_of_pos_left (10^H*x) (by positivity : 0 < 10^v.length)
    unfold H at *
    omega
  exact ⟨i,big,List.IsPrefix.trans
    (quotient_prefix (n:=H) hx (Nat.mul_div_cancel_left x (by positivity : 0 < 10^H)))
    ⟨v,hv⟩⟩

theorem tree_of_rich {a : ℕ → ℕ} (cut : Guarded a 12) (k p : ℕ)
    (h : Rich (Prefixes a 0) (k+1+(Finset.range 12).sup a) p) :
    ObstructionTree a k p := by
  obtain ⟨st,fan⟩ := h
  have hp : 0 < p := by
    obtain ⟨d,_,lo,_⟩ := st
    exact (Nat.pow_pos (by decide : 0<10)).trans_le lo
  let H := (Finset.range 12).sup a
  have complete : Complete a k p := by
    apply complete_of_level cut hp
    intro z hz
    apply clear_seed (by positivity)
    have fact : 10^(k+1+H) = 10^H*10^(k+1) := by rw [Nat.add_comm (k+1),pow_add]
    have small : 10^H*z < 10^(k+1+H) := by
      rw [fact];exact Nat.mul_lt_mul_of_pos_left hz (by positivity)
    have e := fan _ small
    rw [Nat.mul_add,←Nat.mul_assoc,←fact]
    exact e
  refine ⟨complete,?_⟩
  intro Q hq t ht z hz
  apply propagate_stuck pref_strip _ st hz
  · obtain ⟨i,hi⟩ := complete.2 t ht z hz
    rw [←hi];exact hq.2.1 _
  · intro x hx
    obtain ⟨i,e⟩ := hq.2.2 x hx
    exact ⟨i,Nat.zero_le _,e⟩

/-- Every permanent omission would force full growth of the roots
of complete failure trees, at every fixed depth. -/
theorem failure_trees {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (growth : FullGrowth (Set.range a)) {m : ℕ} (hm : 0 < m) (miss : ¬ ∃ i, a i = m)
    (k : ℕ) : FullGrowth (ObstructionTree a k) := by
  have cut : Guarded a 12 := fun _ hi _ _ _ hp hd he =>
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha
      (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1 hi hp hd he
  have f : FullGrowth (Prefixes a 0) := by
    intro b hb
    obtain ⟨j,hj⟩ := growth b hb
    refine ⟨j,fun S hs => hj S ?_⟩
    rintro x hx ⟨i,rfl⟩
    exact hs _ hx ((all_prefixes a).2.1 i)
  obtain ⟨p,avoid⟩ := forbidden ha (all_prefixes a) hm miss
  have h := rich_growth pref_strip f p avoid (k+1+(Finset.range 12).sup a)
  intro b hb
  obtain ⟨j,hj⟩ := h b hb
  exact ⟨j,fun S hs => hj S (fun x hx hr => hs x hx (tree_of_rich cut k x hr))⟩

end Sum301
