import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra0fe9ede7b70e : List ℕ := [28, 114688, 134251016, 268502032, 469762048]
private noncomputable def checkedExtra0fe9ede7b70e : { _u : Unit // acceptedCut wiresExtra0fe9ede7b70e 469878556 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra0fe9ede7b70e : localRefute wiresExtra0fe9ede7b70e 469878556 8 1 := verifiedCut checkedExtra0fe9ede7b70e.2
end PEqualNP.Outside.V_meta_124687__k15
