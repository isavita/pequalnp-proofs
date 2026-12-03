import ExactData

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob8192 : SectionOK job 8192 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob8196 : SectionOK job 8196 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob8200 : SectionOK job 8200 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob8204 : SectionOK job 8204 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob8208 : SectionOK job 8208 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob8212 : SectionOK job 8212 4 := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma partPhysicalJob8216 : SectionOK job 8216 3 := by
  refine ⟨?_, ?_, ?_, True.intro⟩ <;> decide +kernel

lemma passPhysicalJob8192 : SectionOK job 8192 27 := (sectionAppend (sectionAppend partPhysicalJob8192 (sectionAppend partPhysicalJob8196 partPhysicalJob8200)) (sectionAppend (sectionAppend partPhysicalJob8204 partPhysicalJob8208) (sectionAppend partPhysicalJob8212 partPhysicalJob8216)))

end SixInput128114.Certificates
