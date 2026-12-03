import RowSlice0197

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5f505f504c404c40h8

def floors : List (Nat × Nat) := [(0x4c004c004c004c00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_4c004c004c004c00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5f505f504c404c40 target 8 :=
  certifiedFloor 0x5f505f504c404c40 target 0x5110531044000c00 7 false (RootEleven.points 0xe400c4008404040)
    [[0x4c404c40, 0x5f5000004c40, 0x50005000400040, 0xa000a0008000800, 0xf000f000c000c00, 0x1310131000000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5f505f504c404c40h8

lemma f_5f505f504c404c40_8 : LowU true 0x5f505f504c404c40 target 8 := Rows5f505f504c404c40h8.result

namespace Rows5f135f134c004c00h8

def floors : List (Nat × Nat) := [(0x4c004c004c004c00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_4c004c004c004c00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5f135f134c004c00 target 8 :=
  certifiedFloor 0x5f135f134c004c00 target 0x5113531344000c00 7 false (RootEleven.points 0xe000c0008004000)
    [[0x4c004c00, 0x5f1300004c00, 0x13001300000000, 0xa020a0208000800, 0xf030f030c000c00, 0x1313131300000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5f135f134c004c00h8

lemma f_5f135f134c004c00_8 : LowU true 0x5f135f134c004c00 target 8 := Rows5f135f134c004c00h8.result

namespace Rows5f0a5f0a4c084c08h8

def floors : List (Nat × Nat) := [(0x4c004c004c004c00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_4c004c004c004c00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5f0a5f0a4c084c08 target 8 :=
  certifiedFloor 0x5f0a5f0a4c084c08 target 0x5102530244080c08 7 false (RootEleven.points 0xe080c0808004000)
    [[0x4c084c08, 0x5f0a00004c08, 0xa000a00080008, 0xa0a0a0a08080808, 0xf0a0f0a0c080c08, 0x1302130200000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows5f0a5f0a4c084c08h8

lemma f_5f0a5f0a4c084c08_8 : LowU true 0x5f0a5f0a4c084c08 target 8 := Rows5f0a5f0a4c084c08h8.result

namespace Rowsff00f0ccccc0c0h8

def floors : List (Nat × Nat) := [(0xccccc0c0,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ccccc0c0_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xff00f0ccccc0c0 target 8 :=
  certifiedFloor 0xff00f0ccccc0c0 target 0xec00e088c04040 7 true (RootEleven.points 0x130010440c8080)
    [[0xcc00c000, 0xccccc0c0, 0xf00000c0c0, 0xf00000c0c0000, 0x33003000000000, 0x55005044444040]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsff00f0ccccc0c0h8

lemma f_ff00f0ccccc0c0_8 : LowU true 0xff00f0ccccc0c0 target 8 := Rowsff00f0ccccc0c0h8.result

namespace Rowsaaaaa0a0ccccc0c0h8

def floors : List (Nat × Nat) := [(0xccccc0c0,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ccccc0c0_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaaaaa0a0ccccc0c0 target 8 :=
  certifiedFloor 0xaaaaa0a0ccccc0c0 target 0xaaa8a0a088c04040 7 true (RootEleven.points 0x20000440c8080)
    [[0x44444040, 0xccccc0c0, 0xa0a00000c0c0, 0xaa00a000cc00c0, 0xa0a00000c0c0000, 0x2222202000000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaaaaa0a0ccccc0c0h8

lemma f_aaaaa0a0ccccc0c0_8 : LowU true 0xaaaaa0a0ccccc0c0 target 8 := Rowsaaaaa0a0ccccc0c0h8.result

namespace Rowsffff0000ccccc0c0h8

def floors : List (Nat × Nat) := [(0xccccc0c0,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ccccc0c0_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0000ccccc0c0 target 8 :=
  certifiedFloor 0xffff0000ccccc0c0 target 0xaeec000088c04040 7 true (RootEleven.points 0x51130000440c8080)
    [[0xc0c0, 0xccccc0c0, 0xff000000cc00c0, 0xf0f00000c0c0000, 0x3333000000000000, 0x5555000044444040]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsffff0000ccccc0c0h8

lemma f_ffff0000ccccc0c0_8 : LowU true 0xffff0000ccccc0c0 target 8 := Rowsffff0000ccccc0c0h8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0000ccccc0c0_8 : LowU true 0xf0f0000ccccc0c0 target 8 :=
  prove_lowU true true 0xf0f0000ccccc0c0 target 0xe0c000088c04040 [7, 15, 18, 19, 26, 30, 48, 49, 56] [0xccccc0c0] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ccccc0c0_6⟩, True.intro⟩ (by decide +kernel)

namespace Rowsfa00fac8c8c8c8h8

def floors : List (Nat × Nat) := [(0xc8c8c8c8,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c8c8c8c8_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfa00fac8c8c8c8 target 8 :=
  certifiedFloor 0xfa00fac8c8c8c8 target 0xe800e888c04040 7 true (RootEleven.points 0x12001240088888)
    [[0xc800c800, 0xc8c8c8c8, 0xfa0000c8c8, 0xa000a08080808, 0x32003200000000, 0x50005040404040]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsfa00fac8c8c8c8h8

lemma f_fa00fac8c8c8c8_8 : LowU true 0xfa00fac8c8c8c8 target 8 := Rowsfa00fac8c8c8c8h8.result

namespace Rowsaaaaaaaac8c8c8c8h8

def floors : List (Nat × Nat) := [(0xc8c8c8c8,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c8c8c8c8_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaaaaaaaac8c8c8c8 target 8 :=
  certifiedFloor 0xaaaaaaaac8c8c8c8 target 0xaaa8a8a888c04040 7 true (RootEleven.points 0x2020240088888)
    [[0x40404040, 0xc8c8c8c8, 0xaaaa0000c8c8, 0xaa00aa00c800c8, 0xa0a0a0a08080808, 0x2222222200000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsaaaaaaaac8c8c8c8h8

lemma f_aaaaaaaac8c8c8c8_8 : LowU true 0xaaaaaaaac8c8c8c8 target 8 := Rowsaaaaaaaac8c8c8c8h8.result

end SixInput128114
