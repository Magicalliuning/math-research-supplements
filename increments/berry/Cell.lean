import Mathlib

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Kernel-evaluable pair of unsigned numerators, one common denominator.
namespace BerryGrid

def cell (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b, c, d => (a*(c+d), c*(a+b))
  | n+1, a, b, c, d =>
    let X := cell w n (a+w) b c d
    let Y := cell w n a (b+w) c d
    let U := cell w n a b (c+w) d
    let V := cell w n a b c (d+w)
    ((c+d+(n+1)*w)*(a*(X.1-X.2)+b*(Y.1-Y.2)),
     (a+b+(n+1)*w)*(c*(U.2-U.1)+d*(V.2-V.1)))

end BerryGrid
