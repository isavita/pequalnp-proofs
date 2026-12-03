import ConditionalData

namespace SixInput128114.Remaining
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group348 : SectionOK job 348 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group351 : SectionOK job 351 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group354 : SectionOK job 354 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group357 : SectionOK job 357 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

lemma paid348 : SectionOK job 348 12 := (sectionAppend (sectionAppend group348 group351) (sectionAppend group354 group357))

end SixInput128114.Remaining
