import CertificateLiterals

namespace Qutrit.CertificateLiterals
open Qutrit.BernsteinCore

theorem samples :
    (certLit% "r 3 0 105 -6" : List S) = [S.p 0,S.p 105,S.m 6] ∧
    (certLit% "e 1 1 2 2 1 -7 0 19" : CornerEval) = [[(2,[(1,S.m 7),(0,S.p 19)])]] ∧
    (certLit% "y 1 1 2 1 -9 0 38" : List StageYEval) = [[[(1,S.m 9),(0,S.p 38)]]] ∧
    (certLit% "n2 2 1 9 2 4 19" : List (List Nat)) = [[9],[4,19]] ∧
    (certLit% "n4 1 1 1 2 303 109" : List (List (List (List Nat)))) = [[[[303,109]]]] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms samples
end Qutrit.CertificateLiterals
