import Record9
import Profiles

/- The two blocks are (29,58) and (31,62). The score of each block
   with its prime factored out is its squared length. -/
namespace Record9
open Finset Completion DelacorteSparse DelacorteRadialBound PrimeExchange
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def direction (b : Board 9) : Prop :=
  D (b 28) (b 57) < D (b 30) (b 61) ∨
    (D (b 28) (b 57) = D (b 30) (b 61) ∧ finProdFinEquiv (b 28) < finProdFinEquiv (b 30))

theorem two_seats (z : Board 9) (e : restrict z = restrict record) (high : 298854 < siteScore z) :
    D (z 28) (z 57) = 25 ∧ D (z 30) (z 61) = 25 ∧
    finProdFinEquiv (z 30) < finProdFinEquiv (z 28) := by
  obtain ⟨f,step⟩ := free_permutation record z e
  have dz := loss e f step
  rw [value,w_check] at dz
  have a := charge29 f
  have b := charge31 f
  have test29 : ∀ j : Rest 9, w i29 i29 - w i29 j + ret29 j < 10 →
      D (record j.val) (record 57) = 25 ∧ (29 : Fin 81) < finProdFinEquiv (record j.val) := by
    decide +kernel
  have test31 : ∀ j : Rest 9, w i31 i31 - w i31 j + ret31 j < 10 →
      D (record j.val) (record 61) = 25 ∧ finProdFinEquiv (record j.val) = (29 : Fin 81) := by
    decide +kernel
  obtain ⟨u,s⟩ := test29 (f i29) (by omega)
  obtain ⟨v,t⟩ := test31 (f i31) (by omega)
  have p : z 28 = record (f i29).val := step i29
  have q : z 30 = record (f i31).val := step i31
  have r : z 57 = record 57 := congrFun e (⟨57,by decide⟩ : Core 9)
  have l : z 61 = record 61 := congrFun e (⟨61,by decide⟩ : Core 9)
  rw [p,q,r,l,t]
  exact ⟨u,v,s⟩

theorem capped (z : Board 9) (e : restrict z = restrict record) (sort : direction z) :
    siteScore z ≤ 298854 := by
  by_contra! high
  obtain ⟨u,v,lt⟩ := two_seats z e high
  rcases sort with a|⟨_,a⟩
  · rw [u,v] at a;exact lt_irrefl _ a
  exact lt.asymm a

def lossTen : Board 9 := (Equiv.swap (10 : Label 9) 30).trans record
def both : Board 9 := (Equiv.swap (28 : Label 9) 30).trans
    ((Equiv.swap (57 : Label 9) 61).trans record)
def onlyPrimes : Board 9 := (Equiv.swap (28 : Label 9) 30).trans record

theorem scoreTen : siteScore lossTen = 298854 := by
  rw [unordered,show GridR1.score lossTen = 298854 from by decide +kernel];rfl

theorem scoreBoth : siteScore both = 298864 := by
  rw [unordered,show GridR1.score both = 298864 from by decide +kernel];rfl

theorem scoreOnly : siteScore onlyPrimes = 298160 := by
  rw [unordered,show GridR1.score onlyPrimes = 298160 from by decide +kernel];rfl

theorem best_sorted : IsGreatest {t : ℕ | ∃ z : Board 9, restrict z = restrict record ∧
    direction z ∧ siteScore z = t} 298854 := by
  refine ⟨⟨lossTen,?_,?_,scoreTen⟩,?_⟩
  · apply funext;decide +kernel
  · unfold direction;decide +kernel
  rintro _ ⟨z,h,k,rfl⟩
  exact capped z h k

theorem price_obstruction :
    siteScore record = 298864 ∧
    (∀ z : Board 9, restrict z = restrict record → siteScore z ≤ 298864) ∧
    IsGreatest {t : ℕ | ∃ z : Board 9, restrict z = restrict record ∧
       direction z ∧ siteScore z = t} 298854 ∧
    siteScore onlyPrimes = 298160 ∧
    (direction both ∧ restrict both ≠ restrict record ∧ siteScore both = 298864) := by
  refine ⟨value,fun z h => (classify z h).1,best_sorted,scoreOnly,?_,?_,scoreBoth⟩
  · unfold direction;decide +kernel
  intro h
  have a : both 57 = record 57 := congrFun h (⟨57,by decide⟩ : Core 9)
  exact (by decide +kernel : both 57 ≠ record 57) a

end Record9
#check Record9.price_obstruction
#print axioms Record9.two_seats
#print axioms Record9.best_sorted
#print axioms Record9.price_obstruction
