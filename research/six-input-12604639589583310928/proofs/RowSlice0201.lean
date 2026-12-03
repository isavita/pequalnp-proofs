import RowSlice0200

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows555555554c4c4c4ch8

def floors : List (Nat × Nat) := [(0x444444444c4c4c4c,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_444444444c4c4c4c_7,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x555555554c4c4c4c target 8 :=
  certifiedFloor 0x555555554c4c4c4c target 0x51115111440c0c0c 7 false (RootEleven.points 0x444044408404040)
    [[0x8080808, 0x4c4c4c4c, 0x555500004c4c, 0x550055004c004c, 0x50505050c0c0c0c, 0x1111111100000000]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rows555555554c4c4c4ch8

lemma f_555555554c4c4c4c_8 : LowU true 0x555555554c4c4c4c target 8 := Rows555555554c4c4c4ch8.result

end SixInput128114
