import ConditionalData

namespace SixInput128114.Remaining
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group240 : SectionOK job 240 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group243 : SectionOK job 243 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group246 : SectionOK job 246 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group249 : SectionOK job 249 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

lemma paid240 : SectionOK job 240 12 := (sectionAppend (sectionAppend group240 group243) (sectionAppend group246 group249))

end SixInput128114.Remaining
