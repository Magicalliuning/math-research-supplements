import Witness
namespace Pyramid.Kernel
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

theorem all_rays : raysOK angles 1 0 1 = true := by decide +kernel
#print axioms all_rays

theorem first_row : layerOK true angles [some (0,0)] layer1 = true := by decide +kernel
#print axioms first_row

theorem row2 : layerOK false angles layer1 layer2 = true := by decide +kernel
#print axioms row2

theorem row3 : layerOK false angles layer2 layer3 = true := by decide +kernel
#print axioms row3

theorem row4 : layerOK false angles layer3 layer4 = true := by decide +kernel
#print axioms row4

theorem row5 : layerOK false angles layer4 layer5 = true := by decide +kernel
#print axioms row5

theorem row6 : layerOK false angles layer5 layer6 = true := by decide +kernel
#print axioms row6

theorem last_test : terminalOK angles layer6 = true := by decide +kernel
#print axioms last_test
end Pyramid.Kernel
