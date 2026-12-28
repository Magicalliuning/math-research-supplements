import ThabitArchivedSieve

/-! Additional proper divisors found among previously unresolved positions of
PrimeGrid's March 2019 negative-sign input. The two trial batches used 48 and
128 exponents and primes between 96,000,001 and 4,294,967,295. -/
namespace ThabitAdditional30
open ThabitIntervalSieve (Triple)

set_option maxRecDepth 80000
set_option maxHeartbeats 30000000

def extra : List (ℕ × ℕ) := [
  (26147107, 534177023),
  (26160304, 3853455623),
  (26168491, 857201831),
  (26187119, 3075067553),
  (26190539, 236280983),
  (26192767, 2701980817),
  (26220311, 360283289),
  (26221159, 1521703639),
  (26257039, 1213848959),
  (26257327, 285928001),
  (26305999, 305340313),
  (26331751, 229116551),
  (26332747, 1956076943),
  (26392499, 1027795849),
  (26398295, 265242151),
  (26401327, 2687626423),
  (26419327, 155273953),
  (26420759, 1301998039),
  (26501647, 927366431),
  (26501707, 144617233),
  (26528327, 294239999),
  (26569759, 3056173433),
  (26579800, 1084401239),
  (26582707, 1564540577),
  (26595244, 437362697),
  (26599591, 1724244833),
  (26599867, 157421681),
  (26601607, 327027713),
  (26602660, 640792793),
  (26654471, 1118223121)]

theorem excluded {n d : ℕ} (h : (n,d) ∈ extra) : ¬ Triple n := by
  have good : extra.all (fun q => ThabitArchivedSieve.test q.1 q.2) = true := by decide +kernel
  exact ThabitArchivedSieve.sound (List.all_eq_true.mp good _ h)

theorem count : extra.length = 30 := by decide +kernel

theorem distinct : (extra.map Prod.fst).Nodup := by decide +kernel

#print axioms excluded
#print axioms count
#print axioms distinct
end ThabitAdditional30
