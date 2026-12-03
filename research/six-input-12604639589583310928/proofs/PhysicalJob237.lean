import ExactData

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7584 : SectionOK job 7584 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7588 : SectionOK job 7588 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7592 : SectionOK job 7592 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7596 : SectionOK job 7596 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7600 : SectionOK job 7600 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7604 : SectionOK job 7604 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7608 : SectionOK job 7608 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7612 : SectionOK job 7612 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

lemma passPhysicalJob7584 : SectionOK job 7584 32 := (sectionAppend (sectionAppend (sectionAppend partPhysicalJob7584 partPhysicalJob7588) (sectionAppend partPhysicalJob7592 partPhysicalJob7596)) (sectionAppend (sectionAppend partPhysicalJob7600 partPhysicalJob7604) (sectionAppend partPhysicalJob7608 partPhysicalJob7612)))

end SixInput128114.Certificates
