import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtraaebaca40480b : List ℕ := [1344, 86016, 352321536, 4362092800, 17448371200, 22548578304]
private noncomputable def checkedExtraaebaca40480b : { _u : Unit // acceptedCut wiresExtraaebaca40480b 22900987200 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtraaebaca40480b : localRefute wiresExtraaebaca40480b 22900987200 8 1 := verifiedCut checkedExtraaebaca40480b.2
end PEqualNP.Outside.V_meta_124687__k15
