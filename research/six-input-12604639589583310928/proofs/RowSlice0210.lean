import RowSlice0209

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows33333333cccccccch8

def floors : List (Nat × Nat) := [(0xcccccccc,6), (0x300030c0c0c0c0,6), (0x3300cc00cc00,6), (0x33330033cccc00cc,7), (0x33332222cccc8888,6), (0x33000000cc,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccccc_6,⟨f_300030c0c0c0c0_6,⟨f_3300cc00cc00_6,⟨f_33330033cccc00cc_7,⟨f_33332222cccc8888_6,⟨f_33000000cc_4,True.intro⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x33333333cccccccc target 8 :=
  certifiedFloor 0x33333333cccccccc target 0x11131313440c8c8c 7 false (RootEleven.points 0x2220202088c04040)
    [[0xcccccccc, 0x33330000cccc, 0x33003300cc00cc, 0x30303030c0c0c0c, 0x1111111144444444]] floors [.split [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 5 [], .split [.cut 0 [2051], .cut 0 [], .cut 0 [2051], .cut 0 [], .cut 4 [], .cut 0 [3], .cut 2 [], .cut 3 [], .cut 3 [2052], .cut 2 [1027], .cut 2 [1027], .cut 2 [], .cut 2 [1027], .cut 2 [], .cut 1 [], .cut 1 [2051], .cut 1 [2051], .cut 1 [], .cut 5 [], .cut 0 [1027], .cut 5 [], .cut 5 []], .cut 5 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []]]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows33333333cccccccch8

lemma f_33333333cccccccc_8 : LowU true 0x33333333cccccccc target 8 := Rows33333333cccccccch8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3210fa5000000000_5 : LowU true 0x3210fa5000000000 target 5 :=
  prove_lowU true false 0x3210fa5000000000 target 0x1010521000000000 [38, 43, 45, 47, 57, 61] [0xfa5000000000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fa5000000000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_2320afa00000000_4 : LowU true 0x2320afa00000000 target 4 :=
  prove_lowU true true 0x2320afa00000000 target 0x22008e800000000 [33, 36, 41, 49, 52] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3200fac800000000_4 : LowU true 0x3200fac800000000 target 4 :=
  prove_lowU true true 0x3200fac800000000 target 0x2200a8c800000000 [41, 44, 46, 60] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_32320a0a00000000_4 : LowU true 0x32320a0a00000000 target 4 :=
  prove_lowU true false 0x32320a0a00000000 target 0x1012020200000000 [35, 43, 53, 57, 61] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3232323200000000_3 : LowU true 0x3232323200000000 target 3 :=
  prove_lowU true false 0x3232323200000000 target 0x1012121200000000 [37, 45, 53, 57, 61] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
