import InversionLower
import Floorc0000000c000h3
import Floor440000004400h3

namespace SixInput128114
open SynthesisBounds

def trace_cc00cc00cc00cc00_6_0 : List Nat := [0x18200010408c0, 0x820a3840041961, 0x18200010a2800, 0x820a5940041963, 0x630010810a2880, 0x41860001041042, 0x65800041820001, 0x20820a5840041, 0x810418800828a0, 0x81840081041840, 0x81041081800041, 0x42063001]
def trace_cc00cc00cc00cc00_6 : List Nat := trace_cc00cc00cc00cc00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00cc00cc00cc00_6 : LowU true 0xcc00cc00cc00cc00 target 6 :=
  prove_lowU_T true true 0xcc00cc00cc00cc00 target 0x8c008c0088004000 [10, 11, 15, 26, 30, 46, 62] [0x400, 0x800, 0x8000, 0x4000000, 0x40000000, 0x400000000000, 0x4000000000000000] [0xc0000000c000, 0x440000004400] [3, 3] 5 trace_cc00cc00cc00cc00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩⟩ (by decide +kernel)

end SixInput128114
