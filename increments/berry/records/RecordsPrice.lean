import Records
import Price

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Keep the integer loss count at the first possible exception.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

theorem discrete_price (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (len : Space n (p Y))
    (cap : 1 < Y.a → Paid Y.a ((n:ℝ)-3) (Y.b+n-2)) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply space_prior o len
    intro m B i k b good time pos
    have kn : m < n := by omega
    have kl : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1≤n by omega)
    have cmp := b.ge me good
    have mass : s (D Y) < s B := by
      by_contra! low
      have h := ih m kn B (D Y) low ((pD_lt Y).le.trans cmp)
        (space_short kn (pD_lt Y).le len) (by
          intro c
          change Paid Y.a ((m:ℝ)-3) (Y.b+1+m-2)
          exact (cap c).cut (by linarith only [kl]) (by linarith only [kl]))
      rw [G_swap] at h
      exact pos.not_ge (neg_nonneg.mp h)
    by_contra! fail
    obtain ⟨big,_,_⟩ := necessity o b good time
      (show s Y ≤ s B by rw [sD] at mass;linarith) pos fail
    have inc : Y.a ≤ B.a := by
      rw [← ps Y,← ps B]
      exact mul_le_mul cmp (show s Y ≤ s B by rw [sD] at mass;linarith) (s_pos Y).le (p_nonneg B)
    have sep : Y.b+1 < B.b := lt_of_not_ge (fun h =>
      pos.not_ge (G_bad m (A:=D Y) (B:=B) inc h))
    have low : U.a ≤ Y.a := by
      rw [← ps U,← ps Y,me]
      exact mul_le_mul_of_nonneg_left o.order (p_nonneg _)
    have high : U.b ≤ Y.b := by
      have t := mul_le_mul_of_nonneg_left o.order (q_nonneg Y)
      have u : p Y*s U=U.a := by rw [← me,ps]
      have v := ps Y
      unfold s at t u v
      linarith only [t,u,v]
    have two : k+2 ≤ i := by
      have a : (k:ℝ)+1 < i := by linarith only [high,sep,record_loss b]
      have c : k+1 < i := by exact_mod_cast a
      omega
    have small : B.a-Y.a+(m:ℝ) ≤ (n:ℝ)-3 := by
      have t : (m:ℝ)+3+k ≤ n := by exact_mod_cast (show m+3+k ≤ n by omega)
      linarith only [low,b.success,t]
    exact fail.not_ge (gain_cost (paid_gain m big.le inc sep.le
      ((cap big).cut small (by linarith only [small]))).2 pos)

theorem clipped_price (n : ℕ) (a b c d : ℝ) (hn : 3 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : c/(c+d)*(((n-4)/2 : ℕ):ℝ) ≤ 1)
    (cap : let L := d+n-2
           let z := min ((n:ℝ)-3) (L/2)
           (c-1)*z*(L-z) ≤ 2*c*(c+L)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply sub_nonneg.mp
  refine discrete_price n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he
    ((space_floor n (c/(c+d)) (by positivity)).mpr len) ?_
  intro big
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact (exact_paid (show 1 ≤ c from big.le) (show 0 ≤ (n:ℝ)-3 by linarith)
    (show 0 ≤ d+n-2 by linarith)).mpr cap

theorem linear_price (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : c/(c+d)*(((n-4)/2 : ℕ):ℝ) ≤ 1)
    (cap : (c-1)*((n:ℝ)-5) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply sub_nonneg.mp
  exact discrete_price n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he
    ((space_floor n (c/(c+d)) (by positivity)).mpr len)
    (fun big => simple_paid big.le (show (c-1)*((n:ℝ)-3) ≤ 2*c by linarith only [cap]))

theorem clipped_example :
    let a : ℝ := 26/25
    let b : ℝ := 47*a
    let c : ℝ := 21/20
    let d : ℝ := 47*c
    let n : ℕ := 100
    a/(a+b) = c/(c+d) ∧ a+b<c+d ∧ c+d+4<a+b+n ∧ 2<(n:ℝ)*(c/(c+d)) ∧
    2<(c-1)*((n:ℝ)-5) ∧ 2*c+8<n ∧
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,clipped_price 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [min_def]

end
end BerryBuffer
#print axioms BerryBuffer.discrete_price
#print axioms BerryBuffer.clipped_price
#print axioms BerryBuffer.linear_price
#print axioms BerryBuffer.clipped_example
