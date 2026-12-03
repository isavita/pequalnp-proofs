import RowSlice0235

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsc0c0c0ccccccccch7

def floors : List (Nat × Nat) := [(0xcccccccc,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cccccccc_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xc0c0c0ccccccccc target 7 :=
  certifiedFloor 0xc0c0c0ccccccccc target 0xc0c0c0c88c04040 6 true (RootEleven.points 0x440c8c8c)
    [[0xc0c0c0c0, 0xcccccccc, 0xc0c0000cccc, 0xc000c00cc00cc, 0x404040444444444]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsc0c0c0ccccccccch7

lemma f_c0c0c0ccccccccc_7 : LowU true 0xc0c0c0ccccccccc target 7 := Rowsc0c0c0ccccccccch7.result


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00ff00c000c000_7 : LowU true 0xff00ff00c000c000 target 7 :=
  prove_lowU true true 0xff00ff00c000c000 target 0xae00ac0080004000 [15, 30, 40, 41, 44, 46, 56, 60, 62] [0xcf00cf00c000c000] [7] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cf00cf00c000c000_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
