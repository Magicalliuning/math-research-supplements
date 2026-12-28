import ThabitArchiveTotal14903
import ThabitThirdWideFactor

/-! Distinct third-entry exclusions beyond the earlier 2^33 factor bound, checked through 12884901887. -/
namespace ThabitArchiveTotal14933
open ThabitIntervalSieve (Triple)
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def rows : List (ℕ × ℕ) := [(26186308, 11007258841), (26408680, 8718107113), (26606735, 10854162337), (26635747, 10198560857), (27061051, 9006749119), (27302975, 11590088551), (27571687, 9516056353), (27879967, 12639702847), (28016227, 8712709367), (28046347, 12337912207), (28256488, 11361126929), (28429667, 11446789033), (28568299, 11176865071), (28751527, 10477111753), (28837264, 11687183017), (29580019, 12343901617), (29681971, 12233276183), (29773475, 10001022841), (29909140, 9440575553), (30102580, 11532170633), (30571595, 10627561247), (30583411, 10449395839), (30687151, 8858839729), (30705727, 12152216953), (30775816, 11146138217), (30864967, 8631130777), (31070788, 9426904457), (31089940, 10765427801), (31217119, 10176437839), (31221571, 9658157897)]

def indices := ThabitArchiveTotal14903.indices ++ rows.map Prod.fst

private def lookup (n : ℕ) : Bool :=
  (if n≤28837264 then (if n≤27571687 then (if n≤26606735 then (if n≤26186308 then (n==26186308) else (if n≤26408680 then (n==26408680) else (n==26606735))) else (if n≤27061051 then (if n≤26635747 then (n==26635747) else (n==27061051)) else (if n≤27302975 then (n==27302975) else (n==27571687)))) else (if n≤28256488 then (if n≤28016227 then (if n≤27879967 then (n==27879967) else (n==28016227)) else (if n≤28046347 then (n==28046347) else (n==28256488))) else (if n≤28568299 then (if n≤28429667 then (n==28429667) else (n==28568299)) else (if n≤28751527 then (n==28751527) else (n==28837264))))) else (if n≤30583411 then (if n≤29773475 then (if n≤29580019 then (n==29580019) else (if n≤29681971 then (n==29681971) else (n==29773475))) else (if n≤30102580 then (if n≤29909140 then (n==29909140) else (n==30102580)) else (if n≤30571595 then (n==30571595) else (n==30583411)))) else (if n≤30864967 then (if n≤30705727 then (if n≤30687151 then (n==30687151) else (n==30705727)) else (if n≤30775816 then (n==30775816) else (n==30864967))) else (if n≤31089940 then (if n≤31070788 then (n==31070788) else (n==31089940)) else (if n≤31217119 then (n==31217119) else (n==31221571))))))

private theorem valid : rows.all (ThabitThirdWideFactor.test 26 34)=true := by decide +kernel

theorem excluded {n : ℕ} (mem : n∈indices) : ¬Triple n := by
  rcases List.mem_append.mp mem with old | fresh
  · exact ThabitArchiveTotal14903.excluded old
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp fresh
  exact ThabitThirdWideFactor.excluded (List.all_eq_true.mp valid _ h)

theorem count : indices.length=14933 := by
  have size : rows.length=30 := by decide +kernel
  simp only [indices,List.length_append,List.length_map,ThabitArchiveTotal14903.count,size]

theorem distinct : indices.Nodup := by
  let fresh := rows.map Prod.fst
  have unique : fresh.Nodup := by decide +kernel
  have oldMiss : ThabitArchiveTotal14903.indices.all (fun n => !lookup n)=true := by decide +kernel
  have newHit : fresh.all lookup=true := by decide +kernel
  apply List.Nodup.append ThabitArchiveTotal14903.distinct unique
  intro n ho hf
  have no := List.all_eq_true.mp oldMiss n ho
  have yes := List.all_eq_true.mp newHit n hf
  simp [yes] at no

#print axioms excluded
#print axioms count
#print axioms distinct
end ThabitArchiveTotal14933
