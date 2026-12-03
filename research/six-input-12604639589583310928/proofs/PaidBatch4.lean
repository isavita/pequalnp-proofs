import ConditionalData

namespace SixInput128114.Remaining
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group48 : SectionOK job 48 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group51 : SectionOK job 51 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group54 : SectionOK job 54 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group57 : SectionOK job 57 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

lemma paid48 : SectionOK job 48 12 := (sectionAppend (sectionAppend group48 group51) (sectionAppend group54 group57))

end SixInput128114.Remaining
