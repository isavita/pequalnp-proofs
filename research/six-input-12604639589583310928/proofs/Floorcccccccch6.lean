import InversionLower
import Floorc000c000h3
import Floorcccc0000h3

namespace SixInput128114
open SynthesisBounds

def trace_cccccccc_6_0 : List Nat := [0x42800041023001, 0x8000400a0002042, 0x800800064001900, 0x1800063001041, 0x20a3001800063, 0x9000608000630a0, 0x8008c0041041040, 0x900800900800800, 0x8009248c0041800, 0x9208008a48808a0, 0x8c18c0060060001, 0x1041042800041, 0x41042880041820, 0x218200028c2880, 0x20020023020002, 0x60001800060021, 0x1800064001880, 0x8400a3001800063, 0x840023820002842, 0x1800840800800, 0x800060001900062, 0x60001800062001, 0x8000410600028c0, 0x800041061001041, 0x41881800041041, 0x801800041901800, 0x18c18c0041]
def trace_cccccccc_6 : List Nat := trace_cccccccc_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccccccc_6 : LowU true 0xcccccccc target 6 :=
  prove_lowU_T true false 0xcccccccc target 0x440c8c8c [6, 14, 22, 23, 27, 31] [0x40, 0x4000, 0x400000, 0x800000, 0x8000000, 0x80000000] [0xc000c000, 0xcccc0000] [3, 3] 5 trace_cccccccc_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_cccc0000_3⟩, True.intro⟩⟩ (by decide +kernel)

end SixInput128114
