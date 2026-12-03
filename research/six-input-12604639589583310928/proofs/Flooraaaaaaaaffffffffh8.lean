import InversionLower
import Floor33333333h6

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aaaaaaaaffffffff_8 : LowU true 0xaaaaaaaaffffffff target 8 :=
  prove_lowU true true 0xaaaaaaaaffffffff target 0xaaa8a8a8aaf05050 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 24, 26, 28, 30, 33, 41, 49] [0x33333333] [6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_33333333_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
