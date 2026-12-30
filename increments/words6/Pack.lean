import Templates
import Columns
namespace Words6
def allMasks := stage (base bank)
theorem sound_all : Sound allMasks := by
  exact (base_sound (w0_ok.sub (fun _ h => False.elim h)) all_templates).stage
#print axioms sound_all
end Words6
