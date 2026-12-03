import RowSlice0135

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_ffff00cc000000cc_7_0 : List Nat := [0x8018000410c1800, 0x620011c1800041, 0x9039000c70e8000, 0x3083243083203, 0x2431838c00e40e4, 0x470c20e2000840, 0x4104a1ca1c5284, 0x122004800121007, 0x9107880104880, 0x1e00048200281e2, 0x241e1028820004, 0x9a30061e00069a0, 0x880246125009064, 0x184800868840884, 0x418448001a8800, 0x841800041181800, 0xe40030c70e8001, 0xe40030832030e4, 0x30c60e30030e4, 0x409238c01c91e0, 0x2440c20e800704a, 0x1091091ca1ca1c5, 0x9078c0122004880, 0x9078402498e0007, 0x1878001869a0007, 0x1c00010249a3006, 0x3283083203283, 0x2872870c60cb0e0, 0xa046187041181, 0x4104b1862ca2a2, 0x2860e800328a047, 0x1cb1862ca940940, 0x186963009909880, 0x24963006189880, 0x103a000c22c1181, 0x5184800800]
def trace_ffff00cc000000cc_7 : List Nat := trace_ffff00cc000000cc_7_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffff00cc000000cc_7 : LowU true 0xffff00cc000000cc target 7 :=
  prove_lowU_T true true 0xffff00cc000000cc target 0xaeec00cc00000040 [2, 3, 7, 48, 49, 52, 56, 60, 62] [0x4, 0x8, 0x80, 0x1000000000000, 0x2000000000000, 0x10000000000000, 0x100000000000000, 0x1000000000000000, 0x4000000000000000] [0xffff000000000000, 0xff33000000000000, 0xff00cc000000cc, 0x3333000000000000, 0xcc000000cc, 0x5555004400000044, 0xf0f000c0000000c0, 0xffcc00cc000000cc, 0xcccc00cc000000cc, 0xf0f000c0000000c, 0xaaaa008800000088] [5, 4, 5, 2, 2, 4, 4, 5, 4, 3, 3] 6 trace_ffff00cc000000cc_7
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ffff000000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_ff33000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_ff00cc000000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_3333000000000000_2⟩, ⟨⟨by decide, by decide, by decide, f_cc000000cc_2⟩, ⟨⟨by decide, by decide, by decide, f_5555004400000044_4⟩, ⟨⟨by decide, by decide, by decide, f_f0f000c0000000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_ffcc00cc000000cc_5⟩, ⟨⟨by decide, by decide, by decide, f_cccc00cc000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_f0f000c0000000c_3⟩, ⟨⟨by decide, by decide, by decide, f_aaaa008800000088_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_aa88880088_5 : LowU true 0xaa88880088 target 5 :=
  prove_lowU true true 0xaa88880088 target 0xa888800000 [3, 7, 19, 33] [0xaa00880088] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aa00880088_4⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
