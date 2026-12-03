import ConditionalData

namespace SixInput128114.Remaining
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group336 : SectionOK job 336 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group339 : SectionOK job 339 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group342 : SectionOK job 342 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group345 : SectionOK job 345 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

lemma paid336 : SectionOK job 336 12 := (sectionAppend (sectionAppend group336 group339) (sectionAppend group342 group345))

end SixInput128114.Remaining
