import ExactData

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5696 : SectionOK job 5696 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5700 : SectionOK job 5700 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5704 : SectionOK job 5704 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5708 : SectionOK job 5708 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5712 : SectionOK job 5712 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5716 : SectionOK job 5716 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5720 : SectionOK job 5720 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob5724 : SectionOK job 5724 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

lemma passPhysicalJob5696 : SectionOK job 5696 32 := (sectionAppend (sectionAppend (sectionAppend partPhysicalJob5696 partPhysicalJob5700) (sectionAppend partPhysicalJob5704 partPhysicalJob5708)) (sectionAppend (sectionAppend partPhysicalJob5712 partPhysicalJob5716) (sectionAppend partPhysicalJob5720 partPhysicalJob5724)))

end SixInput128114.Certificates
