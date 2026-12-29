import CoreCap
namespace Wave.SOS
def checkCoords (k : Nat) (d step fee R l h P x y z r : Int) (u t : List Int) : Bool :=
   checkCap k d step fee R l h P (three x y z) r u t
end Wave.SOS
