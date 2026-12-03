import RowSlice0158

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_f0fcccc0000cccc_7_0 : List Nat := [0x4020004082085, 0x870820a60e1000, 0x43183183a40082, 0x61869a1001101, 0x61869a1006220, 0x8001861c11c68a0, 0x2082983980187, 0xc60c60e90010e7, 0x9a6001101227001, 0x46046222006186, 0x1078001041819c0, 0x6187040900104, 0xc40e00031061e2, 0x183183a40082085, 0x126004a049c0103, 0x980184880106126, 0x411a28801861a6, 0x8a0006186187840, 0xc31038000c4186, 0xc60e90010439c0, 0x1010449c0043183, 0x44184880106101, 0x11819c0046]
def trace_f0fcccc0000cccc_7 : List Nat := trace_f0fcccc0000cccc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0fcccc0000cccc_7 : LowU true 0xf0fcccc0000cccc target 7 :=
  prove_lowU_T true true 0xf0fcccc0000cccc target 0xe0c8ccc00004040 [2, 3, 7, 10, 11, 15, 46, 48, 49, 56] [0x4, 0x8, 0x80, 0x400, 0x800, 0x8000, 0x400000000000, 0x1000000000000, 0x2000000000000, 0x100000000000000] [0xcccc0000cccc, 0xc0c00000cccc, 0xc0c00000c0c0, 0xf00cc000000cc00, 0xf0fcccc0000c0c0, 0x505444400004444, 0xf0fcccc00000000, 0xf00cc000000cc] [5, 5, 4, 5, 6, 5, 4, 3] 6 trace_f0fcccc0000cccc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc0000cccc_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00000cccc_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_f00cc000000cc00_5⟩, ⟨⟨by decide, by decide, by decide, f_f0fcccc0000c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_505444400004444_5⟩, ⟨⟨by decide, by decide, by decide, f_f0fcccc00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_f00cc000000cc_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
