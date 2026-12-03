import InversionLower

namespace SixInput128114
open SynthesisBounds


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff0000ffff0000_5 : LowU true 0xffff0000ffff0000 target 5 :=
  prove_lowU true true 0xffff0000ffff0000 target 0xaeec0000aaf00000 [16, 17, 18, 19, 24, 26, 28, 30, 48, 49, 52, 56, 60, 62] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

end SixInput128114
