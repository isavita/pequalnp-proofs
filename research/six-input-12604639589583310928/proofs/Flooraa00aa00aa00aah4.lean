import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa00aa00aa00aa_4 : LowU true 0xaa00aa00aa00aa target 4 :=
  prove_lowU true false 0xaa00aa00aa00aa target 0x20002000a00aa [21, 23, 35, 37, 39, 51, 53, 55] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
