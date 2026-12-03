import RowSlice0192

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfafafa00c8c8c800h8

def floors : List (Nat × Nat) := [(0xc8c8c800c8c8c800,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c8c8c800c8c8c800_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfafafa00c8c8c800 target 8 :=
  certifiedFloor 0xfafafa00c8c8c800 target 0xaae8a80088c04000 7 true (RootEleven.points 0x5012520040088800)
    [[0xc8c8c800, 0xfa000000c800, 0xfa000000c80000, 0xa0a0a0008080800, 0x3232320000000000, 0x5050500040404000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfafafa00c8c8c800h8

lemma f_fafafa00c8c8c800_8 : LowU true 0xfafafa00c8c8c800 target 8 := Rowsfafafa00c8c8c800h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44444444c000c000_6 : LowU true 0x44444444c000c000 target 6 :=
  prove_lowU true true 0x44444444c000c000 target 0x444044480004000 [15, 30, 46, 62] [0xc000c000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00c000c000_5 : LowU true 0xcc00c000c000 target 5 :=
  prove_lowU true true 0xcc00c000c000 target 0x8c0080004000 [15, 30, 46] [0xc000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccc0c0c0c0_6 : LowU true 0xccccc0c0c0c0 target 6 :=
  prove_lowU true true 0xccccc0c0c0c0 target 0x8ccc80c04040 [7, 15, 30, 46] [0xcc00c000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00c000c000_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
