import StrongFact49
import StrongFact20
import StrongFact21
import WholeSubsources
import StrongFact1
namespace PEqualNP.Outside.V_meta_125004_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace VerifiedProgress
def closedSources : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 3039, 3055, 3063, 3067, 3069, 3070, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4063, 4091, 4093, 4094]
theorem closed_sources : ∀ a ∈ closedSources, H d3 (B a) 15 := (G FullSubsource.source2015 (G FullSubsource.source2031 (G FullSubsource.source2039 (G FullSubsource.source2043 (G FullSubsource.source2045 (G FullSubsource.source2046 (G FullSubsource.source3039 (G FullSubsource.source3055 (G FullSubsource.source3063 (G FullSubsource.source3067 (G FullSubsource.source3069 (G FullSubsource.source3070 (G FullSubsource.source3551 (G FullSubsource.source3567 (G FullSubsource.source3575 (G FullSubsource.source3579 (G FullSubsource.source3581 (G FullSubsource.source3582 (G FullSubsource.source3583 (G FullSubsource.source3807 (G FullSubsource.source3823 (G FullSubsource.source3831 (G FullSubsource.source3835 (G FullSubsource.source3837 (G FullSubsource.source3838 (G FullSubsource.source3935 (G FullSubsource.source3951 (G FullSubsource.source3959 (G FullSubsource.source3963 (G FullSubsource.source3965 (G FullSubsource.source3966 (G FullSubsource.source3967 (G FullSubsource.source3999 (G FullSubsource.source4015 (G FullSubsource.source4023 (G FullSubsource.source4027 (G FullSubsource.source4029 (G FullSubsource.source4030 (G FullSubsource.source4063 (G FullSubsource.source4091 (G FullSubsource.source4093 (G FullSubsource.source4094 a1))))))))))))))))))))))))))))))))))))))))))
def fiveByFiveMasks : List Nat := [63366479611,33806219231,51254590447,67612438462,64340868859]
theorem restricted_lower : ∀ m ∈ fiveByFiveMasks, H m (B 4095) 12 := (G strongGrid1 (G (transferGrid (m:=33806219231) (a:=4095) strongGrid1 23 0x88c8ce7cf79084d2982da1db19c25946059c5c84d949855b10014204321a3a069b6dc (by decide +kernel)) (G (transferGrid (m:=51254590447) (a:=4095) strongGrid1 30 0x8988da7db79d85928c2ce1cf19124d41d46035931a3db5a05c84d948e55b10014204300221a39d61d69b6e0760 (by decide +kernel)) (G (transferGrid (m:=67612438462) (a:=4095) strongGrid1 15 0x88a8cb7c77888491a030e59c5dd4d949a55b00222065a (by decide +kernel)) (G (transferGrid (m:=64340868859) (a:=4095) strongGrid1 5 0x59c5dd4d949855b (by decide +kernel)) a1)))))
def conditionalMasks : List (Nat × Nat) := [(937393655,4087),(937393655,3071),(66588503998,3071)]
theorem restricted_sources : ∀ p ∈ conditionalMasks, H p.1 (B p.2) 12 := (G strongGrid49 (G strongGrid20 (G strongGrid21 a1)))
theorem count_closed_sources : closedSources.Nodup ∧ closedSources.length = 42 := by decide +kernel
#print axioms restricted_sources
#print axioms closed_sources
#print axioms restricted_lower
#print axioms count_closed_sources
end VerifiedProgress
end PEqualNP.Outside.V_meta_125004_aux
