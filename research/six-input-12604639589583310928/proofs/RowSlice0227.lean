import RowSlice0226

namespace SixInput128114
open SynthesisBounds TableRestriction


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccff00000000_4 : LowU true 0xccff00000000 target 4 :=
  prove_lowU true true 0xccff00000000 target 0x8cec00000000 [32, 33, 36, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00000000cc0000_5 : LowU true 0xff00000000cc0000 target 5 :=
  prove_lowU true true 0xff00000000cc0000 target 0xae00000000c00000 [18, 19, 56, 60, 62] [0xcc00000000cc0000] [4] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00000000cc0000_4⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_3333f3f300000000_5 : LowU true 0x3333f3f300000000 target 5 :=
  prove_lowU true false 0x3333f3f300000000 target 0x1113531300000000 [37, 38, 39, 45, 47, 53, 57, 61] [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccffcc00cc0000_5 : LowU true 0xccffcc00cc0000 target 5 :=
  prove_lowU true true 0xccffcc00cc0000 target 0xccaccc00c00000 [18, 19, 40, 41, 44, 46] [0xff0000000000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff0000000000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_44555500440000_4 : LowU true 0x44555500440000 target 4 :=
  prove_lowU true false 0x44555500440000 target 0x511100040000 [22, 34, 38, 42, 50, 54] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cccccc00cc0000_4 : LowU true 0xcccccc00cc0000 target 4 :=
  prove_lowU true true 0xcccccc00cc0000 target 0xcc8ccc00c00000 [18, 19, 46] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cc00ff00cc0000_4 : LowU true 0xcc00ff00cc0000 target 4 :=
  prove_lowU true true 0xcc00ff00cc0000 target 0xcc00ec00c00000 [18, 19, 32, 33, 36] [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

def trace_ccffff00cc0000_6_0 : List Nat := [0x1041800101900, 0x42001800060060, 0x4900122004141, 0x1620030c4900121, 0xc1141141141141, 0x8408400c3800041, 0x600010c18000c3, 0x884880105041083, 0x8800c3124122004, 0x430450450450c4, 0x408000c30e4840, 0x122004141042000, 0x45880124004880, 0x410c1045045045, 0x162004900120001, 0x30c1141]
def trace_ccffff00cc0000_6 : List Nat := trace_ccffff00cc0000_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccffff00cc0000_6 : LowU true 0xccffff00cc0000 target 6 :=
  prove_lowU_T true true 0xccffff00cc0000 target 0xccacec00c00000 [18, 19, 32, 33, 36, 40, 41, 44, 46] [0x40000, 0x80000, 0x100000000, 0x200000000, 0x1000000000, 0x10000000000, 0x20000000000, 0x100000000000, 0x400000000000] [0xff0000000000, 0xccffcc00cc0000, 0x44555500440000, 0xcccccc00cc0000, 0xcc00ff00cc0000] [3, 5, 4, 4, 4] 5 trace_ccffff00cc0000_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ff0000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_ccffcc00cc0000_5⟩, ⟨⟨by decide, by decide, by decide, f_44555500440000_4⟩, ⟨⟨by decide, by decide, by decide, f_cccccc00cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00ff00cc0000_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInput128114
