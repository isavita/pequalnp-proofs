import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtra91789fc9b790 : List ℕ := [21, 86016, 4294983684, 17179934736, 22548578304]
private noncomputable def checkedExtra91789fc9b790 : { _u : Unit // acceptedCut wiresExtra91789fc9b790 22548664341 6 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtra91789fc9b790 : localRefute wiresExtra91789fc9b790 22548664341 6 1 := verifiedCut checkedExtra91789fc9b790.2
end PEqualNP.Outside.V_meta_124687__k15
