import RowSlice0179

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_c044c044c044_7_0 : List Nat := [0xc1800041081880, 0x410c18c0043041, 0x8400411418c0043, 0x830a00020c1841, 0x20830a00020c2, 0x850a00020a10a1, 0x10000c30e0002, 0x61060001063062, 0x902900082802800, 0xe20e0003103082, 0x800063062001003, 0xa4002802800841, 0xc50e20050c30a4, 0x8c18c00400e1003, 0xa00a0021061001, 0x400e0002902900, 0x8000a1021001800, 0xc30c30c2]
def trace_c044c044c044_7 : List Nat := trace_c044c044c044_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_c044c044c044_7 : LowU true 0xc044c044c044 target 7 :=
  prove_lowU_T true true 0xc044c044c044 target 0x804480404040 [2, 15, 18, 30, 46] [0x4, 0x8000, 0x40000, 0x40000000, 0x400000000000] [0xc0440000c044, 0xc044c044, 0xc000c000c000, 0xc040c040c040, 0x404440444044] [5, 5, 4, 5, 4] 6 trace_c044c044c044_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0440000c044_5⟩, ⟨⟨by decide, by decide, by decide, f_c044c044_5⟩, ⟨⟨by decide, by decide, by decide, f_c000c000c000_4⟩, ⟨⟨by decide, by decide, by decide, f_c040c040c040_5⟩, ⟨⟨by decide, by decide, by decide, f_404440444044_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

namespace Rowsf055f055c044c044h8

def floors : List (Nat × Nat) := [(0xc044c044c044,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c044c044c044_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf055f055c044c044 target 8 :=
  certifiedFloor 0xf055f055c044c044 target 0x5011501140048004 7 false (RootEleven.points 0xa044a04480404040)
    [[0xc044c044, 0xf0550000c044, 0x5000500040004, 0x55005500440044, 0x3011301100000000, 0x5055505540444044]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf055f055c044c044h8

lemma f_f055f055c044c044_8 : LowU true 0xf055f055c044c044 target 8 := Rowsf055f055c044c044h8.result

namespace Rowsf0ffc0ccc0cch8

def floors : List (Nat × Nat) := [(0xc044c044c044,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c044c044c044_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf0ffc0ccc0cc target 8 :=
  certifiedFloor 0xf0ffc0ccc0cc target 0x5013400c808c 7 false (RootEleven.points 0xa0ec80c04040)
    [[0xc0cc0000, 0xc0ccc0cc, 0xf000c000c, 0xff00cc00cc, 0x303300000000, 0x505540444044]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf0ffc0ccc0cch8

lemma f_f0ffc0ccc0cc_8 : LowU true 0xf0ffc0ccc0cc target 8 := Rowsf0ffc0ccc0cch8.result

namespace Rowsc0ccc0ccc0ccc0cch7

def floors : List (Nat × Nat) := [(0xc044c044c044,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c044c044c044_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xc0ccc0ccc0ccc0cc target 7 :=
  certifiedFloor 0xc0ccc0ccc0ccc0cc target 0x80cc80cc80c04040 6 true (RootEleven.points 0x40004000400c808c)
    [[0xc0ccc0cc, 0xc0cc0000c0cc, 0xc000c000c000c, 0xcc00cc00cc00cc, 0x4044404440444044]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsc0ccc0ccc0ccc0cch7

lemma f_c0ccc0ccc0ccc0cc_7 : LowU true 0xc0ccc0ccc0ccc0cc target 7 := Rowsc0ccc0ccc0ccc0cch7.result

namespace Rowsf0fcf0fcc0ccc0cch8

def floors : List (Nat × Nat) := [(0xc0ccc0ccc0ccc0cc,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c0ccc0ccc0ccc0cc_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf0fcf0fcc0ccc0cc target 8 :=
  certifiedFloor 0xf0fcf0fcc0ccc0cc target 0xa0eca0ec80c04040 7 true (RootEleven.points 0x50105010400c808c)
    [[0xc0ccc0cc, 0xf0fc0000c0cc, 0xc000c000c000c, 0xfc00fc00cc00cc, 0x3030303000000000, 0x5054505440444044]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf0fcf0fcc0ccc0cch8

lemma f_f0fcf0fcc0ccc0cc_8 : LowU true 0xf0fcf0fcc0ccc0cc target 8 := Rowsf0fcf0fcc0ccc0cch8.result

namespace Rowsc0ffc0ffc0ccc0cch8

def floors : List (Nat × Nat) := [(0xc0ccc0ccc0ccc0cc,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c0ccc0ccc0ccc0cc_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xc0ffc0ffc0ccc0cc target 8 :=
  certifiedFloor 0xc0ffc0ffc0ccc0cc target 0x80ec80ec80c04040 7 true (RootEleven.points 0x40134013400c808c)
    [[0xc0ccc0cc, 0xc0ff0000c0cc, 0xf000f000c000c, 0x33003300000000, 0xff00ff00cc00cc, 0x4055405540444044]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsc0ffc0ffc0ccc0cch8

lemma f_c0ffc0ffc0ccc0cc_8 : LowU true 0xc0ffc0ffc0ccc0cc target 8 := Rowsc0ffc0ffc0ccc0cch8.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_7700440044004400_6 : LowU true 0x7700440044004400 target 6 :=
  prove_lowU true false 0x7700440044004400 target 0x5100400044000400 [14, 42, 57, 58, 61] [0x440000004400] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc0044444400_6 : LowU true 0xcc0044444400 target 6 :=
  prove_lowU true false 0xcc0044444400 target 0x400044040400 [14, 22, 42, 43, 47] [0x440044444400] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_440044444400_5⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
