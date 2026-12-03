import ConditionalData

namespace SixInput128114.Remaining
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group612 : SectionOK job 612 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group615 : SectionOK job 615 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group618 : SectionOK job 618 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma group621 : SectionOK job 621 3 := by
  refine ⟨?_,?_,?_,True.intro⟩ <;> decide +kernel

lemma paid612 : SectionOK job 612 12 := (sectionAppend (sectionAppend group612 group615) (sectionAppend group618 group621))

end SixInput128114.Remaining
