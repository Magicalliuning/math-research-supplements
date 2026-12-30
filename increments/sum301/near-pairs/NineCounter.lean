import TenPairs
import Mathlib.Data.Nat.Nth

/-!
# Nine shifts do not suffice for general guarded streams

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The example retains the twelve values of the A301743 seed. It is a test
of the guarded hypothesis alone. It does not satisfy the adjacent-sum
law and is not a counterexample to the OEIS conjecture.
-/

namespace Sum301.NineCounter
open Sum301.Crossings Sum301.TermDensityDichotomy Sum301.TenPairs
open scoped Classical
noncomputable section

def Bare (x : ℕ) : Prop :=
  ∀ i : ℕ, (x/10^i)%10 ≠ 0 → (x/10^i/10)%10 = 0

def Safe (x : ℕ) : Prop := Bare x ∧ x%10=0

def initial (i : ℕ) : ℕ := [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0
def Early (x : ℕ) : Prop := ∃ i < 12, initial i=x
def Extra (x : ℕ) : Prop := Safe x ∧ 0<x ∧ ¬ Early x
def stream (i : ℕ) := if i < 12 then initial i else Nat.nth Extra (i-12)

theorem initial_facts :
    (∀ i : Fin 12, 0 < initial i.val ∧ initial i.val<1000 ∧ initial i.val≠5) ∧
    ∀ i j : Fin 12, initial i.val=initial j.val → i=j := by decide

theorem bare_zero : Bare 0 := by intro i; simp

theorem bare_step {x : ℕ} (h : Bare x) {d : ℕ} (hd : d<10)
    (ok : d=0 ∨ x%10=0) : Bare (10*x+d) := by
  intro i
  cases i with
  | zero => rw [pow_zero,Nat.div_one];omega
  | succ i =>
    rw [pow_succ',←Nat.div_div_eq_div_mul,show (10*x+d)/10=x by omega]
    exact h i

theorem bare_trunc {x : ℕ} (h : Bare x) (k : ℕ) : Bare (x/10^k) := by
  intro i
  rw [Nat.div_div_eq_div_mul,←pow_add]
  exact h (k+i)

theorem pad {x : ℕ} (h : Safe x) : Safe (10*x) :=
  ⟨bare_step h.1 (d:=0) (by decide) (Or.inl rfl),by omega⟩

theorem append_digit {x d : ℕ} (h : Safe x) (hd : d<10) :
    Safe (100*x+10*d) := by
  rw [show 100*x+10*d=10*(10*x+d)+0 by ring]
  exact ⟨bare_step (bare_step h.1 hd (Or.inr h.2)) (by decide) (Or.inl rfl),by omega⟩

theorem power_safe (i : ℕ) : Safe (10^(i+1)) := by
  induction i with
  | zero => exact append_digit (x:=0) (d:=1) ⟨bare_zero,rfl⟩ (by decide)
  | succ i ih =>
    rw [pow_succ']
    exact pad ih

theorem infinite : (Set.ofPred Extra).Infinite := by
  intro fin
  obtain ⟨M,hM⟩ := fin.bddAbove
  let x := 10^(M+1000+1)
  have big : M+1000+1 < x := Nat.lt_pow_self (by decide)
  have ex : Extra x := by
    refine ⟨power_safe (M+1000),by omega,?_⟩
    rintro ⟨i,hi,e⟩
    have small : initial i < 1000 := (initial_facts.1 ⟨i,hi⟩).2.1
    omega
  have bound : x ≤ M := hM (show x ∈ Set.ofPred Extra from ex)
  omega

theorem old {i : ℕ} (hi : i<12) : stream i=initial i := if_pos hi
theorem late {i : ℕ} (hi : 12 ≤ i) : stream i=Nat.nth Extra (i-12) := if_neg (by omega)
theorem extra {i : ℕ} (hi : 12 ≤ i) : Extra (stream i) := by
  rw [late hi];exact Nat.nth_mem_of_infinite infinite _

theorem occurs {x : ℕ} (hx : Safe x) (p : 0<x) : ∃ i, stream i=x := by
  by_cases e : Early x
  · obtain ⟨i,hi,g⟩ := e
    exact ⟨i,(old hi).trans g⟩
  have mem : x ∈ Set.range (Nat.nth Extra) := by
    rw [Nat.range_nth_of_infinite infinite]
    exact (show Extra x from ⟨hx,p,e⟩)
  obtain ⟨i,he⟩ := mem
  exact ⟨i+12,by rw [late (by omega),Nat.add_sub_cancel,he]⟩

theorem positive (i : ℕ) : 0 < stream i := by
  rcases lt_or_ge i 12 with h|h
  · rw [old h];exact (initial_facts.1 ⟨i,h⟩).1
  exact (extra h).2.1

theorem injective : Function.Injective stream := by
  intro i j eq
  rcases lt_or_ge i 12 with a|a <;> rcases lt_or_ge j 12 with b|b
  · rw [old a,old b] at eq
    exact congrArg Fin.val (initial_facts.2 ⟨i,a⟩ ⟨j,b⟩ eq)
  · exact ((extra b).2.2 ⟨i,a,(old a).symm.trans eq⟩).elim
  · exact ((extra a).2.2 ⟨j,b,(old b).symm.trans eq.symm⟩).elim
  · rw [late a,late b] at eq
    have g := Nat.nth_injective infinite eq
    omega

theorem misses_five (i : ℕ) : stream i≠5 := by
  rcases lt_or_ge i 12 with h|h
  · rw [old h]
    exact (initial_facts.1 ⟨i,h⟩).2.2
  have hz := (extra h).1.2
  omega

theorem guarded : Guarded stream 12 := by
  intro i hi m d w hm hd e
  change D (stream i) = D m ++ d::w at e
  have digit (t : ℕ) (ht : t ∈ d::w) : t<10 := by
    have h : t ∈ D (stream i) := by rw [e];exact List.mem_append_right _ ht
    exact Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp h)
  have dl := digit d (List.mem_cons_self)
  have du : D (10*m+d) = D m ++ [d] := by
    unfold D
    rw [Nat.add_comm,Nat.digits_add 10 (by decide) d m dl (Or.inl hd),List.reverse_cons]
  have fw : D (stream i) = D (10*m+d) ++ w := by rw [du,List.append_assoc];exact e
  have val := congrArg V fw
  rw [eval_digits,concat,eval_digits] at val
  have small : V w < 10^w.length := by
    have p := Nat.ofDigits_lt_base_pow_length (b:=10) (by decide : 1<10) (l:=w.reverse)
      (fun t ht => digit t (List.mem_cons_of_mem _ (List.mem_reverse.mp ht)))
    simpa only [V,List.length_reverse] using p
  have eq : stream i / 10^w.length = 10*m+d := by
    rw [val,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,zero_add]
  have sub := bare_trunc (extra hi).1.1 w.length
  rw [eq] at sub
  have nz : ((10*m+d)/10^0)%10 ≠ 0 := by rw [pow_zero,Nat.div_one];omega
  have safe : Safe m := by
    have h := bare_trunc sub 1
    have last := sub 0 nz
    rw [pow_one,show (10*m+d)/10=m by omega] at h
    exact ⟨h,by rw [pow_zero,Nat.div_one] at last;omega⟩
  obtain ⟨j,g⟩ := occurs safe hm
  refine ⟨j,?_,g⟩
  by_contra! bad
  have cmp : stream i ≤ stream j := by
    rw [late hi,late (hi.trans bad)]
    exact (Nat.nth_strictMono infinite).monotone (Nat.sub_le_sub_right bad _)
  have le := Nat.div_le_self (stream i) (10^w.length)
  omega

end
end Sum301.NineCounter
