import RowSlice0110

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff0000cccccccch9
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff0000cccccccc target 9 :=
  certifiedStarts (mask := 0x51130000440c8c8c) (flip := false) (pts := points 0xaeec000088c04040) (states := [[0xcccc, 0xcccccccc, 0xff000000cc00cc, 0xf0f00000c0c0c0c, 0x3333000000000000, 0x5555000044444444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffff0000cccccccch9

lemma f_ffff0000cccccccc_9 : LowU true 0xffff0000cccccccc target 9 := Rowsffff0000cccccccch9.result

end SixInput128114
