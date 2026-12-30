import Chain58
import Chain61
namespace DelacorteRadialBound.Eight

theorem both_chains :
    (∀ q, inherited q → objective q ≤ 550468) ↔
    (∀ q, frame58 q → objective q ≤ 550468) ∧
    (∀ q, frame61 q → objective q ≤ 550468) := by
  constructor
  · intro h
    exact ⟨fun q a => h q (included58 q a), fun q b => h q (included61 q b)⟩
  rintro ⟨x,y⟩
  apply aligned_exact.mpr
  intro q h g
  by_contra! big
  rcases g with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact big.not_ge (x q (chain58 q h.1 a b c big))
  exact big.not_ge (y q (chain61 q h.1 a b c big))

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.both_chains
#print axioms DelacorteRadialBound.Eight.both_chains
