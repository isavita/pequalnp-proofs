import InversionLower
import Floorffff0000ffffh8

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaaffffaaaaffff_9 : LowU true 0xaaaaffffaaaaffff target 9 :=
  prove_lowU true true 0xaaaaffffaaaaffff target 0xaaa8acecaaa05050 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 19, 32, 33, 36, 40, 41, 44, 46, 49] [0xffff0000ffff] [8] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff0000ffff_8⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
