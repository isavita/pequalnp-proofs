import InversionLower
import Floorffff0000ffff0000h7

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffaaaaffffaaaa_8 : LowU true 0xffffaaaaffffaaaa target 8 :=
  prove_lowU true false 0xffffaaaaffffaaaa target 0x51130202550faaaa [20, 21, 22, 23, 25, 27, 29, 31, 35, 37, 39, 43, 45, 47, 50, 51, 53, 54, 55, 57, 58, 59, 61, 63] [0xffff0000ffff0000] [7] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff0000ffff0000_7⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
