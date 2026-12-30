import Spoke

/-! A universal marker sees a simple transfer when a path is attached
at vertex zero. In a split the complete path side then has period four
for whether its marker count vanishes modulo three. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def line : (m : ℕ) → SimpleGraph (Fin (m+1))
  | 0 => ⊥
  | m+1 => spoke (line m) {0}

lemma line_adj (n : ℕ) (i j : Fin (n+1)) :
    (line n).Adj i j ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  induction n with
  | zero =>
    rw [line,bot_adj,show i=0 by exact Fin.ext (by omega),show j=0 by exact Fin.ext (by omega)]
    decide
  | succ m ih =>
    rw [line]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        rw [spoke_zero,mem_singleton]
        rw [Fin.ext_iff];simp only [Fin.val_zero,Fin.val_succ];omega
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [adj_comm,spoke_zero,mem_singleton]
        rw [Fin.ext_iff];simp only [Fin.val_zero,Fin.val_succ];omega
      | succ j =>
        rw [spoke_old,ih]
        simp

def cone (G : SimpleGraph (Fin n)) := spoke G univ
def trail (G : SimpleGraph (Fin (n+1))) := spoke G {0}

def localFirst (z : Fin 3) (a : V) :=
  ∑ x, sign (bit x) (bit z)*one (bit x+a)

def localSecond (z : Fin 3) (a : V) :=
  ∑ x, ∑ y, sign (bit x) (bit z)*sign (bit y) (bit x)*one (bit y+(bit x+a))

set_option maxRecDepth 5000 in
lemma local_second : ∀ z a, localSecond z a = localFirst z a - 2*one a := by
  decide +kernel

lemma color_full (c : Fin n → Fin 3) (x : Fin 3) :
    color (extend x c) univ=bit x+color c univ := by
  have he : (univ : Finset (Fin (n+1)))=insert 0 (push univ) := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp [push_mem]
  rw [he,color,sum_insert (push_zero _),extend_zero]
  exact congrArg _ (color_push univ x c)

lemma color_first (c : Fin (n+1) → Fin 3) : color c {0}=bit (c 0) := by
  simp [color]

theorem one_step (G : SimpleGraph (Fin (n+1))) :
    total (cone (trail G)) = ∑ c, weight G c * localFirst (c 0) (color c univ) := by
  rw [cone,trail,spoke_total,sum_extend]
  apply sum_congr rfl
  intro c _
  simp only [spoke_weight,color_full,color_first,localFirst,mul_sum,mul_assoc]

theorem two_steps (G : SimpleGraph (Fin (n+1))) :
    total (cone (trail (trail G))) = total (cone (trail G))-2*total (cone G) := by
  rw [one_step,one_step,cone,spoke_total,sum_extend,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  have h := congrArg (fun z : ℤ => weight G c*z) (local_second (c 0) (color c univ))
  simp only [trail,spoke_weight,color_first,extend_zero,color_full,localFirst,localSecond,
    mul_sum,mul_sub,mul_assoc] at h ⊢
  rw [h]
  ring

noncomputable def coneValue (m : ℕ) := score (cone (line m))

theorem recurrence (m : ℕ) : coneValue (m+2)=coneValue (m+1)-2*coneValue m := by
  have h := two_steps (line m)
  rw [three_score (0:Fin (m+4)),three_score (0:Fin (m+3)),three_score (0:Fin (m+2))] at h
  unfold coneValue
  rw [line,line]
  unfold trail at h
  linarith

lemma start_value : coneValue 0 = -1 ∧ coneValue 1=5 := by
  let H := line 0
  have hz : total H=3 := by unfold H;rw [line];simp [total,weight]
  have he (c : Fin 1 → Fin 3) : color c univ=bit (c 0) := by
    rw [show (univ : Finset (Fin 1))={0} by decide,color_first]
  have h0 : total (cone H)=total H*(-1) := by
    rw [cone,spoke_total,total,sum_mul]
    apply sum_congr rfl
    intro c _
    rw [he,show ∀ x : Fin 3, one (bit x) = -1 by decide +kernel]
  have h1 : total (cone (trail H))=total H*5 := by
    rw [one_step,total,sum_mul]
    apply sum_congr rfl
    intro c _
    rw [he,show ∀ x : Fin 3, localFirst x (bit x) = 5 by decide +kernel]
  rw [three_score (0:Fin 2),hz] at h0
  rw [three_score (0:Fin 3),hz] at h1
  change score (cone H) = -1 ∧ score (cone (trail H)) = 5
  constructor <;>linarith

theorem period_four (m : ℕ) : coneValue (m+4) ≡ -coneValue m [ZMOD 3] := by
  have h1 := recurrence m
  have h2 := recurrence (m+1)
  have h3 := recurrence (m+2)
  rw [Int.modEq_iff_dvd]
  exact ⟨coneValue (m+1)-coneValue m,by linarith⟩

theorem vanishing_path (m : ℕ) : 3 ∣ connectingCount (cone (line (4*m+3))) := by
  have he : coneValue (4*m+3) ≡ 0 [ZMOD 3] := by
    induction m with
    | zero =>
      rw [show 4*0+3=3 by decide,recurrence 1,recurrence 0,start_value.1,start_value.2]
      decide
    | succ m ih =>
      rw [show 4*(m+1)+3=(4*m+3)+4 by omega]
      exact (period_four _).trans (by simpa only [neg_zero] using ih.neg)
  let F := cone (line (4*m+3))
  have hh : normCount F ≡ 0 [ZMOD 3] := (score_mod 0 F).symm.trans he
  rw [Int.modEq_zero_iff_dvd,normCount] at hh
  have hh' := dvd_mul_of_dvd_right hh ((-1:ℤ)^F.edgeSet.ncard)
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at hh'
  exact_mod_cast hh'

#print axioms line_adj
#print axioms two_steps
#print axioms recurrence
#print axioms start_value
#print axioms period_four
#print axioms vanishing_path
end OMA.S_half_connected_spanning_subgraphs.Phase
