import RowSlice0152

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffaaaacccc8888h9
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffaaaacccc8888 target 9 :=
  certifiedStarts (mask := 0xaeeca8a888c00000) (flip := true) (pts := points 0x51130202440c8888) (states := [[0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffaaaacccc8888h9

lemma f_ffffaaaacccc8888_9 : LowU true 0xffffaaaacccc8888 target 9 := Rowsffffaaaacccc8888h9.result

end SixInput128114
