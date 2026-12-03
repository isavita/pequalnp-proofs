import RowSlice0199

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfaf0faf0c8c0c8c0h8

def floors : List (Nat × Nat) := [(0xf0f00000c0c0,5), (0xf0f0c0c0c0c0,6), (0xf0f0f0f0c000c000,6), (0xf000f0c0c0c0c0,6), (0xc0c0c0c0c0c0c0c0,5), (0xc0c0c0c0,4), (0x50505050c0c0c0c0,6), (0xf0f0f000c0c0c000,6), (0xf0f0f000c0c0c0,6), (0xfa000000c800,5), (0xf050f050c040c040,6), (0x50f0000040c0,5), (0x5a005a0048004800,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f0f00000c0c0_5,⟨f_f0f0c0c0c0c0_6,⟨f_f0f0f0f0c000c000_6,⟨f_f000f0c0c0c0c0_6,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_c0c0c0c0_4,⟨f_50505050c0c0c0c0_6,⟨f_f0f0f000c0c0c000_6,⟨f_f0f0f000c0c0c0_6,⟨f_fa000000c800_5,⟨f_f050f050c040c040_6,⟨f_50f0000040c0_5,⟨f_5a005a0048004800_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfaf0faf0c8c0c8c0 target 8 :=
  certifiedFloor 0xfaf0faf0c8c0c8c0 target 0xaae0a8e088c04040 7 true (RootEleven.points 0x5010521040008880)
    [[0xc8c0c8c0, 0xfaf00000c8c0, 0xf000f000c000c0, 0xa000a0008000800, 0x3230323000000000, 0x5050505040404040]] floors [.split [.cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 7 [], .cut 8 [], .cut 7 [], .cut 7 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 9 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 10 [], .cut 10 [], .cut 10 [], .cut 10 [], .cut 11 [], .cut 11 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 12 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfaf0faf0c8c0c8c0h8

lemma f_faf0faf0c8c0c8c0_8 : LowU true 0xfaf0faf0c8c0c8c0 target 8 := Rowsfaf0faf0c8c0c8c0h8.result

end SixInput128114
