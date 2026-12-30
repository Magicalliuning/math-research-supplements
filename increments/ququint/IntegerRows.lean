import HalfPlane

/-!
# Exact integer data for a test of the two-direction bound
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
namespace QuquintInteger

def input (x : F2) : GaussianInt :=
  let r : Fin 5 → Fin 5 → ℤ := ![![120,-60,0,0,-60], ![-37,0,59,60,0],
    ![60,-37,-60,-60,-37], ![60,97,-60,-60,97], ![97,0,60,60,0]]
  let s : Fin 5 → Fin 5 → ℤ := ![![0,2,-2,2,-3], ![0,-2,-7,0,2],
    ![-1,5,5,-3,-3], ![0,0,5,-4,-2], ![-1,1,-4,4,0]]
  ⟨r (x 0) (x 1),s (x 0) (x 1)⟩

def weight (z : GaussianInt) : ℤ := z.re*z.re + z.im*z.im
def nrm (z : F2 → GaussianInt) := ∑ x, weight (z x)
def coll (z : F2 → GaussianInt) (u : F2) :=
  ∑ x, weight (z (x+u)) * weight (z x)
def corr (z : F2 → GaussianInt) (u w : F2) : GaussianInt :=
  ∑ x, star (z (x+w+u)) * z (x+w) * (z (x+u) * star (z x))
def energy (z : F2 → GaussianInt) (u : F2) :=
  ∑ w ∈ S, weight (corr z u w)
def axisNum (z : F2 → GaussianInt) :=
  (26*coll z 0 - 2 * nrm z ^ 2)^2 + ∑ u ∈ S, (26*coll z u - nrm z ^ 2)^2
def both : Finset F2 := S.filter fun x => x 0 = 0 ∨ x 1 = 0
def rowNum (z : F2 → GaussianInt) (u : F2) :=
  (25*coll z u - nrm z ^ 2)^2 + 625*energy z u
def twoNum (z : F2 → GaussianInt) := ∑ u ∈ both, rowNum z u
def fullNum (z : F2 → GaussianInt) :=
  (coll z 0)^2 + ∑ u ∈ S, (2*(coll z u)^2+energy z u)

lemma nrm_input : nrm input = 90041 := by decide +kernel
lemma axis_input : axisNum input = 88011160339676840 := by decide +kernel
lemma card_both : both.card = 8 := by decide
lemma two_input : twoNum input = 21030053664067391788 := by decide +kernel

private def pack (k : ZMod 5) :=
  ∑ u ∈ S, if u 0 = k then (2*(coll input u)^2+energy input u) else 0

private lemma block0 : pack 0 = 793538364970035204 := by decide +kernel
private lemma block1 : pack 1 = 994713927286349540 := by decide +kernel
private lemma block2 : pack 2 = 993009575011743144 := by decide +kernel
private lemma block3 : pack 3 = 993009575011743144 := by decide +kernel
private lemma block4 : pack 4 = 994713927286349540 := by decide +kernel

lemma full_input : fullNum input = 5171769283367844221 := by
  have eq : fullNum input = (coll input 0)^2 + ∑ k, pack k := by
    unfold fullNum pack
    rw [sum_comm (s := (univ : Finset (ZMod 5))) (t := S)]
    simp
  have hu : (univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide
  have hc : coll input 0 = 634652593 := by decide +kernel
  rw [eq,hu,hc]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton,block0,block1,block2,block3,block4]
  norm_num

end QuquintInteger
