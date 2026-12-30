import ThabitPrefix196Table

/-! Additional proper divisors for the exceptional exponents in the interval sieve. -/
namespace ThabitPrefix196Refined
open ThabitIntervalSieve

def remaining : List ℕ := [66347, 66599, 66995, 68975, 69808, 93007, 94447, 94715, 95371, 104824, 106360, 107887, 108367, 113471, 122611, 125191, 125971, 126215, 126676, 127168, 129400, 130175, 131779, 134188, 135088, 136336, 137116, 138688, 141391, 143567, 144035, 144211, 144547, 148324, 148579, 150139, 150787, 151807, 154027, 154480, 154687, 158119, 158179, 159040, 159299, 160228, 160387, 161767, 161800, 161851, 162400, 163699, 164884, 167255, 169588, 172540, 174019, 177871, 179207, 179860, 184339, 184747, 188980, 195796, 195904]
private def eliminated : List ℕ := [69907, 74371, 77899, 83359, 88156, 88271, 92047, 95740, 100804, 101179, 110296, 150587, 152611, 171088, 180467, 182267, 185011, 187111]

set_option exponentiation.threshold 400000
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem bad {n d : ℕ} (lo : 7<n) (chk : rowTest n 1 (d,[]) = true) : ¬ Triple n := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(d,[])) chk lo (n:=n) le_rfl (by omega) hp)

private theorem at69907 : ¬ Triple 69907 := bad (d:=4239500357696309) (by decide) (by decide +kernel)

private theorem at74371 : ¬ Triple 74371 := bad (d:=38344592161) (by decide) (by decide +kernel)

private theorem at77899 : ¬ Triple 77899 := bad (d:=91184358246767) (by decide) (by decide +kernel)

private theorem at83359 : ¬ Triple 83359 := bad (d:=3297197158781) (by decide) (by decide +kernel)

private theorem at88156 : ¬ Triple 88156 := bad (d:=970347872561) (by decide) (by decide +kernel)

private theorem at88271 : ¬ Triple 88271 := bad (d:=33083459221) (by decide) (by decide +kernel)

private theorem at92047 : ¬ Triple 92047 := bad (d:=6346228077883) (by decide) (by decide +kernel)

private theorem at95740 : ¬ Triple 95740 := bad (d:=9001789003) (by decide) (by decide +kernel)

private theorem at100804 : ¬ Triple 100804 := bad (d:=11291324761) (by decide) (by decide +kernel)

private theorem at101179 : ¬ Triple 101179 := bad (d:=6695807777) (by decide) (by decide +kernel)

private theorem at110296 : ¬ Triple 110296 := bad (d:=2775856950385564879) (by decide) (by decide +kernel)

private theorem at150587 : ¬ Triple 150587 := bad (d:=4874064959) (by decide) (by decide +kernel)

private theorem at152611 : ¬ Triple 152611 := bad (d:=4907142319) (by decide) (by decide +kernel)

private theorem at171088 : ¬ Triple 171088 := bad (d:=12175815787) (by decide) (by decide +kernel)

private theorem at180467 : ¬ Triple 180467 := bad (d:=9114223883) (by decide) (by decide +kernel)

private theorem at182267 : ¬ Triple 182267 := bad (d:=4412497681) (by decide) (by decide +kernel)

private theorem at185011 : ¬ Triple 185011 := bad (d:=8235910847) (by decide) (by decide +kernel)

private theorem at187111 : ¬ Triple 187111 := bad (d:=6679655627) (by decide) (by decide +kernel)

private theorem cover : ThabitPrefix196Table.remaining.all
    (fun n => remaining.contains n || eliminated.contains n) = true := by decide +kernel

theorem candidates {n : ℕ} (lo : 65537≤n) (hi : n≤196608) (hp : Triple n) : n ∈ remaining := by
  have mem := ThabitPrefix196Table.candidates lo hi hp
  have split := List.all_eq_true.mp cover n mem
  simp only [Bool.or_eq_true,List.contains_iff_mem] at split
  rcases split with h|h
  · exact h
  · simp only [eliminated,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (at69907 hp).elim
    · exact (at74371 hp).elim
    · exact (at77899 hp).elim
    · exact (at83359 hp).elim
    · exact (at88156 hp).elim
    · exact (at88271 hp).elim
    · exact (at92047 hp).elim
    · exact (at95740 hp).elim
    · exact (at100804 hp).elim
    · exact (at101179 hp).elim
    · exact (at110296 hp).elim
    · exact (at150587 hp).elim
    · exact (at152611 hp).elim
    · exact (at171088 hp).elim
    · exact (at180467 hp).elim
    · exact (at182267 hp).elim
    · exact (at185011 hp).elim
    · exact (at187111 hp).elim

#print axioms candidates
end ThabitPrefix196Refined
