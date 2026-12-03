import InversionLower
import Floorc0000000c000h3
import Floor440000004400h3

namespace SixInput128114
open SynthesisBounds

def trace_ff000000ff00_6_0 : List Nat := [0x62880041820001, 0x924001020001041, 0x800042820002082, 0x42062062001801, 0x820a5880081900, 0x628000410a0800, 0x20820a4880041, 0x41060002082820, 0x1081081041800, 0x42060001042064, 0x42060001]
def trace_ff000000ff00_6 : List Nat := trace_ff000000ff00_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff000000ff00_6 : LowU true 0xff000000ff00 target 6 :=
  prove_lowU_T true false 0xff000000ff00 target 0x53000000af00 [12, 14, 42, 43, 45, 47] [0x1000, 0x4000, 0x40000000000, 0x80000000000, 0x200000000000, 0x800000000000] [0xc0000000c000, 0x440000004400] [3, 3] 5 trace_ff000000ff00_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_440000004400_3⟩, True.intro⟩⟩ (by decide +kernel)

end SixInput128114
