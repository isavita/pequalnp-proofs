import RowSlice0196

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfaaafaaac888c888h8

def floors : List (Nat × Nat) := [(0xfa000000c800,5), (0xc888c888,5), (0xc080c080,3), (0x4088408840884088,5), (0xf000f000c000c000,4), (0x5a005a0048004800,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_fa000000c800_5,⟨f_c888c888_5,⟨f_c080c080_3,⟨f_4088408840884088_5,⟨f_f000f000c000c000_4,⟨f_5a005a0048004800_5,True.intro⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfaaafaaac888c888 target 8 :=
  certifiedFloor 0xfaaafaaac888c888 target 0xaaa8a8a888804000 7 true (RootEleven.points 0x5002520240088888)
    [[0xc888c888, 0xfaaa0000c888, 0xaa00aa00880088, 0xa0a0a0a08080808, 0x3222322200000000, 0x5000500040004000]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 1 [], .split [.cut 1 [], .cut 1 [], .cut 0 [34], .cut 0 [2082], .cut 0 [2049], .cut 1 []], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfaaafaaac888c888h8

lemma f_faaafaaac888c888_8 : LowU true 0xfaaafaaac888c888 target 8 := Rowsfaaafaaac888c888h8.result

end SixInput128114
