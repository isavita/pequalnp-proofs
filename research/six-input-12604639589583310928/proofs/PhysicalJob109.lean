import ExactData

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3488 : SectionOK job 3488 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3492 : SectionOK job 3492 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3496 : SectionOK job 3496 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3500 : SectionOK job 3500 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3504 : SectionOK job 3504 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3508 : SectionOK job 3508 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3512 : SectionOK job 3512 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob3516 : SectionOK job 3516 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

lemma passPhysicalJob3488 : SectionOK job 3488 32 := (sectionAppend (sectionAppend (sectionAppend partPhysicalJob3488 partPhysicalJob3492) (sectionAppend partPhysicalJob3496 partPhysicalJob3500)) (sectionAppend (sectionAppend partPhysicalJob3504 partPhysicalJob3508) (sectionAppend partPhysicalJob3512 partPhysicalJob3516)))

end SixInput128114.Certificates
