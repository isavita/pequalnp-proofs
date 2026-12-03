import RowSlice0186

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsf0f0ffffc000cc00h8

def floors : List (Nat × Nat) := [(0xff000000cc00,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ff000000cc00_6,True.intro⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf0f0ffffc000cc00 target 8 :=
  certifiedFloor 0xf0f0ffffc000cc00 target 0xa0e0acec80004000 7 true (RootEleven.points 0x5010531340008c00)
    [[0xc000cc00, 0xf0f00000c00, 0xffff0000cc00, 0xf000ff00000000, 0x3030333300000000, 0x5050555540004400]] floors [.cut 0 []]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) floorAvailable (by decide +kernel)
end Rowsf0f0ffffc000cc00h8

lemma f_f0f0ffffc000cc00_8 : LowU true 0xf0f0ffffc000cc00 target 8 := Rowsf0f0ffffc000cc00h8.result

end SixInput128114
