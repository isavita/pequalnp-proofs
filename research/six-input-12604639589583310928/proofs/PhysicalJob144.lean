import ExactData

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4608 : SectionOK job 4608 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4612 : SectionOK job 4612 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4616 : SectionOK job 4616 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4620 : SectionOK job 4620 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4624 : SectionOK job 4624 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4628 : SectionOK job 4628 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4632 : SectionOK job 4632 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob4636 : SectionOK job 4636 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

lemma passPhysicalJob4608 : SectionOK job 4608 32 := (sectionAppend (sectionAppend (sectionAppend partPhysicalJob4608 partPhysicalJob4612) (sectionAppend partPhysicalJob4616 partPhysicalJob4620)) (sectionAppend (sectionAppend partPhysicalJob4624 partPhysicalJob4628) (sectionAppend partPhysicalJob4632 partPhysicalJob4636)))

end SixInput128114.Certificates
