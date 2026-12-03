import GridSampling
import LocalFloor11

namespace PEqualNP.Outside.V_meta_124687__k15.ProjectionFinderExample

private def cells : List ℕ := [0, 0, 0, 0, 0, 0, 22, 16, 28, 0, 10, 4, 19, 13, 7, 0, 7, 1, 18, 12, 24, 0, 6, 0, 20, 14, 26, 0, 8, 2]
private def sourceWires : List ℕ := [23, 94208, 6029312, 17043521, 68174084, 272696336, 386408578]
private def destinationWires : List ℕ := [3520, 14417920, 17043520, 34087040, 68382976, 545392640, 922746880]

/-- The search output reproduces the promised domain, target, and every wire image. -/
theorem checked_images :
    sampleCells cells 937393600 392000983 = 937393600 ∧
    sampleCells cells 937393600 123028677 = 668288192 ∧
    sourceWires.map (sampleCells cells 937393600) = [545392640, 34087040, 17043520, 14417920, 922746880, 3520, 68382976] := by
  decide +kernel

/-- This restriction rules out a circuit with ten gates and at most one NOT
for the source promise and starting wire set in example-projection.json. -/
theorem checked_lower_bound : localRefute sourceWires 392000983 10 1 := by
  apply transfer_sampled_floor (B := 937393600) (known := destinationWires) cells
    checked_images.1 (by decide +kernel) (by decide +kernel)
  · unfold inAvailM
    decide +kernel
  · intro h
    apply cert_f11
    exact build_mono_u (build_mono (build_subset h (by decide +kernel)) (by decide)) (by decide)

end PEqualNP.Outside.V_meta_124687__k15.ProjectionFinderExample

#print axioms PEqualNP.Outside.V_meta_124687__k15.ProjectionFinderExample.checked_images
#print axioms PEqualNP.Outside.V_meta_124687__k15.ProjectionFinderExample.checked_lower_bound
