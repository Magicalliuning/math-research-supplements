import CombineLayers

/-!
The sole prescribed-sums premise, identified with Chen, Fu, Wang and Zhou,
Theorem 1.1 (2005), in a version with empty bins allowed.
Liuning Peng with OpenAI Codex.
-/
open Finset
namespace PositiveBlocks

def Prescribed : Prop :=
  ∀ l m : ℕ, 1 ≤ l → ∀ t : Fin m → ℕ,
    (∑ i, t i) = tri l → (∑ i, little l (t i)) ≤ 1 →
    ∃ f : Fin m → Bag, (∑ i, f i) = row l ∧ ∀ i, (f i).sum = t i

lemma prescribed_layer (h : Prescribed) : OneLayer := by
  intro l c a b d e q pl hc ht hi
  let t : Fin (q+4) → ℕ :=
    Fin.cons a (Fin.cons b (Fin.cons d (Fin.cons e (fun _ : Fin q => c))))
  have expand {M : Type} [AddCommMonoid M] (F : ℕ → M) :
      (∑ i, F (t i)) = F a + (F b + (F d + (F e + q • F c))) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [t,Fin.cons_zero,Fin.cons_succ,sum_const,card_univ,Fintype.card_fin]
  have mass : ∑ i, t i = tri l := by
    have s := expand id
    simp only [id_eq,smul_eq_mul,mul_comm q c] at s
    omega
  have lim : ∑ i, little l (t i) ≤ 1 := by
    rw [expand (little l), show little l c = 0 from if_neg (by omega),smul_eq_mul,mul_zero]
    omega
  obtain ⟨f,hf,weight⟩ := h l (q+4) pl t mass lim
  have zero (i) (hz : t i = 0) : f i = 0 := by
    have sm := weight i
    have le := (row_length (f i) (fun v hv => by
      have vv : v ∈ row l := by rw [← hf]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp vv
      have := Multiset.mem_singleton.mp hj
      omega)).1
    exact Multiset.card_eq_zero.mp (by omega)
  let u := fun i : Fin q => f i.succ.succ.succ.succ
  let ia := (0 : Fin (q+4))
  let ib := (0 : Fin (q+3)).succ
  let id' := (0 : Fin (q+2)).succ.succ
  let ie := (0 : Fin (q+1)).succ.succ.succ
  have ta : t ia = a := by simp only [Fin.cons_zero,t,ia]
  have tb : t ib = b := by simp only [Fin.cons_zero,Fin.cons_succ,t,ib]
  have td : t id' = d := by simp only [Fin.cons_zero,Fin.cons_succ,t,id']
  have te : t ie = e := by simp only [Fin.cons_zero,Fin.cons_succ,t,ie]
  refine ⟨f ia,f ib,f id',f ie,∑ i, u i,(weight ia).trans ta,(weight ib).trans tb,
    (weight id').trans td,(weight ie).trans te,fun z => zero _ (ta.trans z),
    fun z => zero _ (tb.trans z),fun z => zero _ (td.trans z),fun z => zero _ (te.trans z),?_,?_⟩
  · apply Pack.batch
    intro i _
    apply Pack.single
    unfold u
    rw [weight]; simp [t]
  · rw [← hf,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [ia,ib,id',ie,u,add_assoc]

theorem long_rows_of_prescribed (h : Prescribed) : LongRows :=
  long_rows_of_one_layer (prescribed_layer h)
end PositiveBlocks
