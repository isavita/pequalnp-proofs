import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wiresExtradf8b9c05f81e : List ℕ := [56, 14680064, 136315400, 272630800, 939524096]
private noncomputable def checkedExtradf8b9c05f81e : { _u : Unit // acceptedCut wiresExtradf8b9c05f81e 954207800 8 1 = true } :=
  ⟨(), by decide +kernel⟩
theorem refuteExtradf8b9c05f81e : localRefute wiresExtradf8b9c05f81e 954207800 8 1 := verifiedCut checkedExtradf8b9c05f81e.2
end PEqualNP.Outside.V_meta_124687__k15
