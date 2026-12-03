import RowSlice0078

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffcccccccch9

def floors : List (Nat × Nat) := [(0xcccccccccccc,8)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccccccccc_8,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffcccccccc target 9 :=
  certifiedFloor 0xffffcccccccc target 0x5313440c8c8c 8 false (RootEleven.points 0xacec88c04040)
    [[0xcccc0000, 0xcccccccc, 0xff00cc00cc, 0xf0f0c0c0c0c, 0x333300000000, 0x555544444444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffffcccccccch9

lemma f_ffffcccccccc_9 : LowU true 0xffffcccccccc target 9 := Rowsffffcccccccch9.result

namespace Rowseeeecccccccch9

def floors : List (Nat × Nat) := [(0xcccccccccccc,8)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccccccccc_8,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xeeeecccccccc target 9 :=
  certifiedFloor 0xeeeecccccccc target 0xacec88c04040 8 true (RootEleven.points 0x4202440c8c8c)
    [[0xcccc0000, 0xcccccccc, 0xee00cc00cc, 0xe0e0c0c0c0c, 0x222200000000, 0x444444444444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowseeeecccccccch9

lemma f_eeeecccccccc_9 : LowU true 0xeeeecccccccc target 9 := Rowseeeecccccccch9.result

namespace Rowscfcfcccccccch9

def floors : List (Nat × Nat) := [(0xcccccccccccc,8)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccccccccc_8,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xcfcfcccccccc target 9 :=
  certifiedFloor 0xcfcfcccccccc target 0x4303440c8c8c 8 false (RootEleven.points 0x8ccc88c04040)
    [[0xcccc0000, 0xcccccccc, 0xcf00cc00cc, 0x30300000000, 0xf0f0c0c0c0c, 0x454544444444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowscfcfcccccccch9

lemma f_cfcfcccccccc_9 : LowU true 0xcfcfcccccccc target 9 := Rowscfcfcccccccch9.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88880088_2 : LowU true 0x88880088 target 2 :=
  prove_lowU true false 0x88880088 target 0x80088 [23, 27, 31] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)

def trace_c8c800c8_5_0 : List Nat := [0x800081001800, 0xa1021000021002, 0xe30038000a0003, 0x20002080001800, 0x8c38001238000a0, 0x11038008e38c0, 0x42042041040820, 0xa2022002001840, 0x800104123021004, 0x41041000060004, 0x20e2002101840, 0xc3080001081022, 0x838c00e2003800, 0x230e10048e2002, 0xa00040e10238e3, 0x20001000040, 0xa2022022]
def trace_c8c800c8_5 : List Nat := trace_c8c800c8_5_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c800c8_5 : LowU true 0xc8c800c8 target 5 :=
  prove_lowU_T true true 0xc8c800c8 target 0x88c00040 [3, 7, 19, 30] [0x8, 0x80, 0x80000, 0x40000000] [0xc8c80000, 0xc0c000c0, 0xc800c8, 0x88880088] [3, 3, 2, 2] 4 trace_c8c800c8_5
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c8c80000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c000c0_3⟩, ⟨⟨by decide, by decide, by decide, f_c800c8_2⟩, ⟨⟨by decide, by decide, by decide, f_88880088_2⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c800c800_3 : LowU true 0xc800c800 target 3 :=
  prove_lowU true false 0xc800c800 target 0x40008800 [14, 27, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c80808_4 : LowU true 0xc8c80808 target 4 :=
  prove_lowU true false 0xc8c80808 target 0x40080808 [22, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c8c84040_4 : LowU true 0xc8c84040 target 4 :=
  prove_lowU true true 0xc8c84040 target 0x88c04040 [19, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_40c840c8_4 : LowU true 0x40c840c8 target 4 :=
  prove_lowU true false 0x40c840c8 target 0x40080088 [6, 14, 22, 23] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c888c888_4 : LowU true 0xc888c888 target 4 :=
  prove_lowU true false 0xc888c888 target 0x40088888 [14, 23, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c808c808_4 : LowU true 0xc808c808 target 4 :=
  prove_lowU true false 0xc808c808 target 0x40088808 [14, 27, 31] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c840c840_4 : LowU true 0xc840c840 target 4 :=
  prove_lowU true true 0xc840c840 target 0x88404040 [11, 15, 30] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_88888888_2 : LowU true 0x88888888 target 2 :=
  prove_lowU true false 0x88888888 target 0x88888 [23, 27, 31] [] [] 1
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_8888c8c8_3 : LowU true 0x8888c8c8 target 3 :=
  prove_lowU true false 0x8888c8c8 target 0x88888 [6, 14, 23, 27, 31] [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
