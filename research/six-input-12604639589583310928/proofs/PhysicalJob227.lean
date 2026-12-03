import ExactData

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7264 : SectionOK job 7264 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7268 : SectionOK job 7268 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7272 : SectionOK job 7272 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7276 : SectionOK job 7276 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7280 : SectionOK job 7280 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7284 : SectionOK job 7284 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7288 : SectionOK job 7288 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob7292 : SectionOK job 7292 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

lemma passPhysicalJob7264 : SectionOK job 7264 32 := (sectionAppend (sectionAppend (sectionAppend partPhysicalJob7264 partPhysicalJob7268) (sectionAppend partPhysicalJob7272 partPhysicalJob7276)) (sectionAppend (sectionAppend partPhysicalJob7280 partPhysicalJob7284) (sectionAppend partPhysicalJob7288 partPhysicalJob7292)))

end SixInput128114.Certificates
