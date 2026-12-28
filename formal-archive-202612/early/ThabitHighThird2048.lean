import ThabitThirdFactor

/-! Proper divisors of the third term for additional exponents from the March 2019
PrimeGrid input. The prime search in this block covers 1,024,000,003 through 2,048,000,001. -/
namespace ThabitHighThird2048

def rows : List (ℕ × ℕ) := [
  (27145060, 1528026641), (27293788, 1792142137), (27306307, 1366555847), (27607216, 1850962457), (27647179, 1435235057),
  (27705607, 1439013167), (27969547, 1700080127), (27993076, 1512029999), (28161575, 1245774847), (28182040, 1226917303),
  (28367347, 1641884281), (28393667, 1981265633), (28571039, 1927368671), (28601476, 1668304553), (28665064, 1990886087),
  (28904359, 1665535127), (28909987, 2015357657), (28940527, 1270503713), (28998619, 1056880711), (29137951, 1129153799),
  (29161120, 1278181097), (29171251, 1449290039), (29432807, 1165641913), (29494819, 1026341689), (29574751, 1061501209),
  (29621807, 1281439151), (29879539, 1429732319), (30225808, 1689660961), (30249496, 1631075777), (30406895, 1054380113),
  (30436840, 1050893009), (30444427, 1054450057), (30477448, 1985590721), (30549040, 1950831529), (30610691, 1139800087),
  (30809500, 1351250743), (30986020, 1842464537), (31089088, 1803213319), (31218880, 1144538537), (31511911, 1846830023),
  (31520087, 1121118953), (31595707, 1890854489)]

private theorem checked : rows.all ThabitThirdFactor.test = true := by decide +kernel

theorem proper {n d : ℕ} (h : (n,d) ∈ rows) : 1<d ∧ d<ThabitPrimeSieve.third n ∧ d ∣ ThabitPrimeSieve.third n :=
  ThabitThirdFactor.proper (List.all_eq_true.mp checked _ h)

theorem excluded {n d : ℕ} (h : (n,d) ∈ rows) : ¬ThabitIntervalSieve.Triple n :=
  ThabitThirdFactor.excluded (List.all_eq_true.mp checked _ h)

theorem count : rows.length=42 := by decide +kernel

#print axioms proper
#print axioms excluded
#print axioms count
end ThabitHighThird2048
