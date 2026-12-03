import RowSlice0019

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffff00cccccc00h10
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffff00cccccc00 target 10 :=
  certifiedStarts (mask := 0xaeecac0088c04000) (flip := true) (pts := points 0x51135300440c8c00) (states := [[0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x3333330000000000, 0x5555550044444400]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffff00cccccc00h10

lemma f_ffffff00cccccc00_10 : LowU true 0xffffff00cccccc00 target 10 := Rowsffffff00cccccc00h10.result

end SixInput128114
