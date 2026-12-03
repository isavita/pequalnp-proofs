import RowSlice0236

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11

def floors : List (Nat × Nat) := [(0xffffffff0000cccc,9), (0xccffccffcccccccc,10), (0xffff0000cccccccc,9), (0xffffff00cccccc00,10), (0xffff00ffcccc00cc,9), (0xffffffffcccc0000,8), (0xfffff0f0ccccc0c0,10), (0xffffcccccccc,9), (0xcf03cf03cc00cc00,9), (0xff00ffcccccccc,9), (0xffffffff000000cc,8), (0xff00ff00cc0ccc0c,9), (0xffffffffc0c0c0c0,9), (0xf0fffff0c0ccccc,9), (0xffff0000ccccc0c0,8), (0xffff5555cccc4444,9), (0xcccccccccccccccc,9), (0xa0a0a0ac8c8c8c8,8), (0xaaaaaaaac8c8c8c8,8), (0xffffcccccccccccc,10), (0xf0fcccccccc,8), (0xfff0f0f0ccc0c0c0,8), (0xf0f0f0f0c8c8c8c8,8), (0xfafaf0f0c8c8c0c0,8), (0xcfcfcfcfcccccccc,10), (0xfcfcfcfccccccccc,10), (0xfafafafac8c8c8c8,9), (0x5f5f5f5f4c4c4c4c,9), (0xa0a0a0acccccccc,8), (0x33333333cccccccc,8), (0xa0afafa0808c8c8,8), (0xc0cfcfc0c0ccccc,8), (0xcfcfcccccccc,9), (0xffffaaaacccc8888,9), (0xaaaaffff8888cccc,9), (0xffffff0044444400,8), (0x55555500cccccc00,9), (0xffffffff00004444,8), (0xf055f055c044c044,8), (0xff0f0000cc0ccc0c,8), (0xffccffcccccccccc,10), (0xffaaffaacc00cc00,9), (0xaa55ff008844cc,8), (0xffff00cccccc,8), (0xfff00000ccc0ccc0,8), (0x5500ffff4400cccc,8), (0x55555555c4c4c4c4,8), (0xf5f50000c4c4,7), (0xccccffffcccccccc,10), (0xfafa0000c8c8c8c8,8), (0xfff0fff0cc00cc00,9), (0xff33ff33c000c000,8), (0xfff0fff0c0c0c0c0,8), (0xff00f000ccccc0c0,9), (0xfaf0faf0c8c0c8c0,8), (0xfff0fff0ccc0ccc,8), (0xff55ff55cc00cc00,9), (0x5f135f134c004c00,8), (0x5f0a5f0a4c084c08,8), (0x50505050c8c8c8c8,8), (0xffff3333cccc0000,8), (0x3333ffff0000c0c0,8), (0xffffaaaa88888888,8), (0xffff0000cccc0c0c,8), (0xeeeeeeeecccccccc,10), (0xe0e0e0ecccccccc,8), (0xddddddddcccccccc,10), (0xf0f0000cccccccc,8), (0xff00ffc0ccc0cc,8), (0xffff00ff00cc00cc,8), (0xf0f0000ccccc0c0,8), (0xf0f0cccccccc,8), (0xaaaaaaaacccccccc,8), (0xaaaaffff88888888,8), (0xaaaa0000cccccccc,8), (0xff00fff0cc00ccc0,9), (0xff000000cccccccc,8), (0x50ff50ff40cc40cc,8), (0xff0fff0fc000c000,8), (0xfaaafaaac888c888,8), (0xff00ff00cc00cc00,8), (0xffccffcccc00cc00,9), (0x3300ffff0000cccc,8), (0xff00ff55cc00cc44,9), (0xcccc5555cccc4444,8), (0xccccf0f0ccccc0c0,9), (0xccf0ccf0ccc0ccc0,9), (0xcc0cff0fcc0ccc0c,9), (0xff00f0f0cc00c0c0,8), (0xf500f5f5c400c4c4,8), (0xccff00ffcccc00cc,8), (0x55005555cc00cccc,8), (0xccaaccaacc88cc88,9), (0xcc55cc55cc44cc44,9), (0xffaa0000cc88cc88,8), (0x5550fff04440ccc0,8), (0x5555ff004444cc00,8), (0x550055ff440044cc,8), (0xffaaff00cc88cc00,9), (0xf5f0f5f0c4c0c4c0,8), (0xccffccffcc00cc00,9), (0x5555f5f54444c4c4,8), (0xff0ff000cc0cc000,8), (0xf00ffff0c00cccc,8), (0x5f505f504c404c40,8), (0xff33cc00cc00cc00,9), (0x55f555f544c444c4,8), (0xccff4455cccc4444,8), (0xaa00ffff8800cccc,8), (0xffff0000cccccc00,8), (0xcc44ff55cc44cc44,9), (0x44445555cccccccc,9), (0xffffffff44004400,8), (0xffff2222cccc0000,8), (0xcc88ffaacc88cc88,9), (0xcfcfc0c0ccccc0c0,9), (0xf2f2f2f2c0c0c0c0,8), (0xc8c8fafac8c8c8c8,9), (0x45454545cccccccc,9), (0xccccaaaacccc8888,8), (0x50505050cccccccc,8), (0x7777770044444400,8), (0xccccff00cccccc00,9), (0xff00cccccc00cccc,9), (0x55555555cc00cc00,8), (0xfffff0f0cc00c000,8), (0x3333ff330000cc00,8), (0xff55ff55c040c040,8), (0x55ff50f044cc40c0,8), (0xf5f5f5f5c400c400,8), (0xfffff0f044444040,8), (0xffffcc00cc00,8), (0xff0000cccccc00,8), (0xffffffff00c000c0,8), (0xf000f0cccccccc,8), (0xf0a0f0acc88cc88,8), (0xffffffff88008800,8), (0xaa00aacccccccc,8), (0xff00ffffcc00cc00,9), (0xfffff0f000cc00c0,8), (0xf0f0f00cccccc00,8), (0x5555ffff4400cc00,8), (0xffffffff00880088,8), (0xf000fcccccccc,8), (0xffffcccccc00cc00,9), (0xccccffffcc00cc00,9), (0xff33ff00cc00cc00,9), (0xf0ffc0ccc0cc,8), (0xf0f0ffffc000cc00,8), (0xf0fcf0fcc0ccc0cc,8), (0x303ffff0000cccc,8), (0xfcfcfcfccc00cc00,9), (0xeeeeeeee00cc00cc,8), (0xaa00aacc88cc88,8), (0xaaaaaaaacc88cc88,8), (0x5050505cccccccc,8), (0xf000f00cccccccc,8), (0x54545454cccccccc,9), (0xf0fff000c0ccc0,8), (0x5500ff004444cccc,8), (0xc0c0c0ccccccccc,7), (0xcc0ccc0ccc0ccc0c,8), (0xff00ff00ccc0ccc0,9), (0xff00ff00cc44cc44,9), (0xffffffff0000c0c0,8), (0xffffffff00cc0000,8), (0xffffc0c0cccc,8), (0xffff0c0ccccc,8), (0xffff555544444444,8), (0xffaaffaac080c080,8), (0xa0affff0808cccc,8), (0xf500f500c400c400,7), (0x5c5c5c5c4c4c4c4c,8), (0x2222ffff0000cccc,8), (0xaaaaffff0000cccc,8), (0xeeeeeeeec0c0c0c0,8), (0xff00ff00c0c0c0c0,8), (0xf5f5c4c4c4c4,8), (0xffffccccc0c0c0c0,8), (0xcfc0cfc0ccc0ccc0,9), (0xff00f0ccccc0c0,8), (0xfa00fac8c8c8c8,8), (0x55005500cc88cc88,8), (0xff55f050cc44c040,8), (0xff50ff50cc40cc40,9), (0x4c5f4c5f4c4c4c4c,8), (0x55ff44cc44cc,8), (0xff00ff00cc88cc88,9), (0x55558888cccc,8), (0x50555055c0ccc0cc,8), (0xaaaacccccccc,8), (0x55445544cccccccc,9), (0x44554455cccccccc,9), (0xff0aff0acc08cc08,9), (0xaa00ff558800cc44,8), (0xf555f555c444c444,8), (0xcc88cc88cc88cc88,8), (0xffffff0088888800,8), (0xff00ff00c000c000,7), (0xffff0000cccc8888,8), (0xffff8888cccc,8), (0xeeeecccccccc,9), (0xeeeeeeeecc00cc00,9), (0xdd88dd88cc88cc88,9), (0xd8d8d8d8c8c8c8c8,8), (0xcfcfcfcfc0c0c0c0,8), (0x5f5f4c4c4c4c,8), (0xffffcccc44444444,8), (0xfffff000ccccc000,8), (0x44ff44ff44cc44cc,8), (0xc4f5c4f5c4c4c4c4,8), (0xee44ee44cc44cc44,9), (0xf4f4f4f4c4c4c4c4,8), (0xc5c5c5c5c4c4c4c4,8), (0x4e4e4e4e4c4c4c4c,8), (0x555555554c4c4c4c,8), (0xaaaaa0a0ccccc0c0,8), (0xff0fcc0ccc0c,8), (0xaa00aa00cccccccc,8), (0x44444444cccccccc,8), (0xff33f030cc00c000,8), (0xffff5555cc004400,8), (0xf5f5f500c4c4c4,8), (0xaaffff0088cccc,8), (0xaaaaff008888cc00,8), (0xfafafa00c8c8c800,8), (0x5050ffff4040cccc,8), (0xffff00cccccc00cc,8), (0xdd0ddd0dcc0ccc0c,9), (0xee22ee22cc00cc00,9), (0xff22ff22cc00cc00,9), (0xc0ffc0ffc0ccc0cc,8), (0xffff0000cccc00cc,8), (0x55005500cccccccc,8), (0xcacacacac8c8c8c8,8), (0x55055505cc0ccc0c,8), (0xffff5050cccc4040,8)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffffffff0000cccc_9,⟨f_ccffccffcccccccc_10,⟨f_ffff0000cccccccc_9,⟨f_ffffff00cccccc00_10,⟨f_ffff00ffcccc00cc_9,⟨f_ffffffffcccc0000_8,⟨f_fffff0f0ccccc0c0_10,⟨f_ffffcccccccc_9,⟨f_cf03cf03cc00cc00_9,⟨f_ff00ffcccccccc_9,⟨f_ffffffff000000cc_8,⟨f_ff00ff00cc0ccc0c_9,⟨f_ffffffffc0c0c0c0_9,⟨f_f0fffff0c0ccccc_9,⟨f_ffff0000ccccc0c0_8,⟨f_ffff5555cccc4444_9,⟨f_cccccccccccccccc_9,⟨f_a0a0a0ac8c8c8c8_8,⟨f_aaaaaaaac8c8c8c8_8,⟨f_ffffcccccccccccc_10,⟨f_f0fcccccccc_8,⟨f_fff0f0f0ccc0c0c0_8,⟨f_f0f0f0f0c8c8c8c8_8,⟨f_fafaf0f0c8c8c0c0_8,⟨f_cfcfcfcfcccccccc_10,⟨f_fcfcfcfccccccccc_10,⟨f_fafafafac8c8c8c8_9,⟨f_5f5f5f5f4c4c4c4c_9,⟨f_a0a0a0acccccccc_8,⟨f_33333333cccccccc_8,⟨f_a0afafa0808c8c8_8,⟨f_c0cfcfc0c0ccccc_8,⟨f_cfcfcccccccc_9,⟨f_ffffaaaacccc8888_9,⟨f_aaaaffff8888cccc_9,⟨f_ffffff0044444400_8,⟨f_55555500cccccc00_9,⟨f_ffffffff00004444_8,⟨f_f055f055c044c044_8,⟨f_ff0f0000cc0ccc0c_8,⟨f_ffccffcccccccccc_10,⟨f_ffaaffaacc00cc00_9,⟨f_aa55ff008844cc_8,⟨f_ffff00cccccc_8,⟨f_fff00000ccc0ccc0_8,⟨f_5500ffff4400cccc_8,⟨f_55555555c4c4c4c4_8,⟨f_f5f50000c4c4_7,⟨f_ccccffffcccccccc_10,⟨f_fafa0000c8c8c8c8_8,⟨f_fff0fff0cc00cc00_9,⟨f_ff33ff33c000c000_8,⟨f_fff0fff0c0c0c0c0_8,⟨f_ff00f000ccccc0c0_9,⟨f_faf0faf0c8c0c8c0_8,⟨f_fff0fff0ccc0ccc_8,⟨f_ff55ff55cc00cc00_9,⟨f_5f135f134c004c00_8,⟨f_5f0a5f0a4c084c08_8,⟨f_50505050c8c8c8c8_8,⟨f_ffff3333cccc0000_8,⟨f_3333ffff0000c0c0_8,⟨f_ffffaaaa88888888_8,⟨f_ffff0000cccc0c0c_8,⟨f_eeeeeeeecccccccc_10,⟨f_e0e0e0ecccccccc_8,⟨f_ddddddddcccccccc_10,⟨f_f0f0000cccccccc_8,⟨f_ff00ffc0ccc0cc_8,⟨f_ffff00ff00cc00cc_8,⟨f_f0f0000ccccc0c0_8,⟨f_f0f0cccccccc_8,⟨f_aaaaaaaacccccccc_8,⟨f_aaaaffff88888888_8,⟨f_aaaa0000cccccccc_8,⟨f_ff00fff0cc00ccc0_9,⟨f_ff000000cccccccc_8,⟨f_50ff50ff40cc40cc_8,⟨f_ff0fff0fc000c000_8,⟨f_faaafaaac888c888_8,⟨f_ff00ff00cc00cc00_8,⟨f_ffccffcccc00cc00_9,⟨f_3300ffff0000cccc_8,⟨f_ff00ff55cc00cc44_9,⟨f_cccc5555cccc4444_8,⟨f_ccccf0f0ccccc0c0_9,⟨f_ccf0ccf0ccc0ccc0_9,⟨f_cc0cff0fcc0ccc0c_9,⟨f_ff00f0f0cc00c0c0_8,⟨f_f500f5f5c400c4c4_8,⟨f_ccff00ffcccc00cc_8,⟨f_55005555cc00cccc_8,⟨f_ccaaccaacc88cc88_9,⟨f_cc55cc55cc44cc44_9,⟨f_ffaa0000cc88cc88_8,⟨f_5550fff04440ccc0_8,⟨f_5555ff004444cc00_8,⟨f_550055ff440044cc_8,⟨f_ffaaff00cc88cc00_9,⟨f_f5f0f5f0c4c0c4c0_8,⟨f_ccffccffcc00cc00_9,⟨f_5555f5f54444c4c4_8,⟨f_ff0ff000cc0cc000_8,⟨f_f00ffff0c00cccc_8,⟨f_5f505f504c404c40_8,⟨f_ff33cc00cc00cc00_9,⟨f_55f555f544c444c4_8,⟨f_ccff4455cccc4444_8,⟨f_aa00ffff8800cccc_8,⟨f_ffff0000cccccc00_8,⟨f_cc44ff55cc44cc44_9,⟨f_44445555cccccccc_9,⟨f_ffffffff44004400_8,⟨f_ffff2222cccc0000_8,⟨f_cc88ffaacc88cc88_9,⟨f_cfcfc0c0ccccc0c0_9,⟨f_f2f2f2f2c0c0c0c0_8,⟨f_c8c8fafac8c8c8c8_9,⟨f_45454545cccccccc_9,⟨f_ccccaaaacccc8888_8,⟨f_50505050cccccccc_8,⟨f_7777770044444400_8,⟨f_ccccff00cccccc00_9,⟨f_ff00cccccc00cccc_9,⟨f_55555555cc00cc00_8,⟨f_fffff0f0cc00c000_8,⟨f_3333ff330000cc00_8,⟨f_ff55ff55c040c040_8,⟨f_55ff50f044cc40c0_8,⟨f_f5f5f5f5c400c400_8,⟨f_fffff0f044444040_8,⟨f_ffffcc00cc00_8,⟨f_ff0000cccccc00_8,⟨f_ffffffff00c000c0_8,⟨f_f000f0cccccccc_8,⟨f_f0a0f0acc88cc88_8,⟨f_ffffffff88008800_8,⟨f_aa00aacccccccc_8,⟨f_ff00ffffcc00cc00_9,⟨f_fffff0f000cc00c0_8,⟨f_f0f0f00cccccc00_8,⟨f_5555ffff4400cc00_8,⟨f_ffffffff00880088_8,⟨f_f000fcccccccc_8,⟨f_ffffcccccc00cc00_9,⟨f_ccccffffcc00cc00_9,⟨f_ff33ff00cc00cc00_9,⟨f_f0ffc0ccc0cc_8,⟨f_f0f0ffffc000cc00_8,⟨f_f0fcf0fcc0ccc0cc_8,⟨f_303ffff0000cccc_8,⟨f_fcfcfcfccc00cc00_9,⟨f_eeeeeeee00cc00cc_8,⟨f_aa00aacc88cc88_8,⟨f_aaaaaaaacc88cc88_8,⟨f_5050505cccccccc_8,⟨f_f000f00cccccccc_8,⟨f_54545454cccccccc_9,⟨f_f0fff000c0ccc0_8,⟨f_5500ff004444cccc_8,⟨f_c0c0c0ccccccccc_7,⟨f_cc0ccc0ccc0ccc0c_8,⟨f_ff00ff00ccc0ccc0_9,⟨f_ff00ff00cc44cc44_9,⟨f_ffffffff0000c0c0_8,⟨f_ffffffff00cc0000_8,⟨f_ffffc0c0cccc_8,⟨f_ffff0c0ccccc_8,⟨f_ffff555544444444_8,⟨f_ffaaffaac080c080_8,⟨f_a0affff0808cccc_8,⟨f_f500f500c400c400_7,⟨f_5c5c5c5c4c4c4c4c_8,⟨f_2222ffff0000cccc_8,⟨f_aaaaffff0000cccc_8,⟨f_eeeeeeeec0c0c0c0_8,⟨f_ff00ff00c0c0c0c0_8,⟨f_f5f5c4c4c4c4_8,⟨f_ffffccccc0c0c0c0_8,⟨f_cfc0cfc0ccc0ccc0_9,⟨f_ff00f0ccccc0c0_8,⟨f_fa00fac8c8c8c8_8,⟨f_55005500cc88cc88_8,⟨f_ff55f050cc44c040_8,⟨f_ff50ff50cc40cc40_9,⟨f_4c5f4c5f4c4c4c4c_8,⟨f_55ff44cc44cc_8,⟨f_ff00ff00cc88cc88_9,⟨f_55558888cccc_8,⟨f_50555055c0ccc0cc_8,⟨f_aaaacccccccc_8,⟨f_55445544cccccccc_9,⟨f_44554455cccccccc_9,⟨f_ff0aff0acc08cc08_9,⟨f_aa00ff558800cc44_8,⟨f_f555f555c444c444_8,⟨f_cc88cc88cc88cc88_8,⟨f_ffffff0088888800_8,⟨f_ff00ff00c000c000_7,⟨f_ffff0000cccc8888_8,⟨f_ffff8888cccc_8,⟨f_eeeecccccccc_9,⟨f_eeeeeeeecc00cc00_9,⟨f_dd88dd88cc88cc88_9,⟨f_d8d8d8d8c8c8c8c8_8,⟨f_cfcfcfcfc0c0c0c0_8,⟨f_5f5f4c4c4c4c_8,⟨f_ffffcccc44444444_8,⟨f_fffff000ccccc000_8,⟨f_44ff44ff44cc44cc_8,⟨f_c4f5c4f5c4c4c4c4_8,⟨f_ee44ee44cc44cc44_9,⟨f_f4f4f4f4c4c4c4c4_8,⟨f_c5c5c5c5c4c4c4c4_8,⟨f_4e4e4e4e4c4c4c4c_8,⟨f_555555554c4c4c4c_8,⟨f_aaaaa0a0ccccc0c0_8,⟨f_ff0fcc0ccc0c_8,⟨f_aa00aa00cccccccc_8,⟨f_44444444cccccccc_8,⟨f_ff33f030cc00c000_8,⟨f_ffff5555cc004400_8,⟨f_f5f5f500c4c4c4_8,⟨f_aaffff0088cccc_8,⟨f_aaaaff008888cc00_8,⟨f_fafafa00c8c8c800_8,⟨f_5050ffff4040cccc_8,⟨f_ffff00cccccc00cc_8,⟨f_dd0ddd0dcc0ccc0c_9,⟨f_ee22ee22cc00cc00_9,⟨f_ff22ff22cc00cc00_9,⟨f_c0ffc0ffc0ccc0cc_8,⟨f_ffff0000cccc00cc_8,⟨f_55005500cccccccc_8,⟨f_cacacacac8c8c8c8_8,⟨f_55055505cc0ccc0c_8,⟨f_ffff5050cccc4040_8,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffffcccccccc target 0xaeecacec88c04040 (points 0x51135313440c8c8c) = true := by decide +kernel
def nodeState0 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 0, 0, 0, 0)

def nodeState1 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group1_0States : List Position := (readCodes 20 0xc40840f30b30730330e30a30d30930530130c30830f20b20720f10b10710).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffffcccccccc target 8 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [2181], .cut 0 [], .cut 2 [], .cut 1 [3205], .cut 2 [], .cut 3 [], .cut 3 [133], .cut 4 [], .cut 5 [], .cut 4 [], .cut 5 [], .cut 3 [133], .cut 3 [133], .cut 3 [], .cut 3 [133], .cut 3 [], .cut 3 [133], .cut 6 [], .cut 6 [133]] (by decide +kernel)

def nodeState2 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def group2_0States : List Position := (readCodes 12 0xd30c30830430f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffffcccccccc target 7 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1120], .cut 7 [3236, 1120], .cut 0 [1093], .cut 2 [1092], .cut 8 [133, 1120], .cut 9 [133, 1120], .cut 10 [1093], .cut 11 [133, 1120], .cut 12 [133, 1120], .cut 12 [133, 1120], .cut 12 [133, 1120], .cut 13 [3141]] (by decide +kernel)

def nodeState3 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group3_0States : List Position := (readCodes 11 0xb40740340540840b20720520820b10710).map (stepNumber 0xffffffffcccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffffffffcccccccc target 6 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120], .cut 1 [69, 166, 1152], .cut 6 [133, 1120], .cut 13 [69, 3174], .cut 14 [2117, 1125], .cut 6 [3205, 166, 1152], .cut 6 [133, 1120], .cut 1 [2117, 1126], .cut 1 [], .cut 1 [2117], .cut 1 [133, 1120]] (by decide +kernel)

def nodeState4 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group4_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffffffffcccccccc target 5 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [3141, 2150, 1120]] (by decide +kernel)

def nodeState5 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffffffcccccccc target 5 nodeState5 :=
  joinSelected (ps := []) (codes := (readCodes 41 0xc708708769c1c77a01c71d70871d80870971c729c1c72dc08768f0872dc78f78f1d8bbb1c73c71c71cf08728708708f1d8ba31d83d8797e0f8078076ab)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group4_1States : List Position := (readCodes 3 0xb31831a21).map (stepNumber 0xffffffffcccccccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xffffffffcccccccc target 5 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152]] (by decide +kernel)

def nodeState6 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffffffcccccccc target 5 nodeState6 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x29c3dc0870872dc0c70870878631d878f78fc661c778f1c71d708778f0870970dc7977972dc1c73c71c71cf08728708708f7877874dc78f2dc8078074e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group4_2States : List Position := (readCodes 1 0xa51).map (stepNumber 0xffffffffcccccccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_2 : verifiedNodes 0xffffffffcccccccc target 5 group4_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 1120, 2183, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffffffcccccccc target 6 nodeState4 :=
  joinSelected (ps := (group4_0States ++ ([nodeState5] ++ (group4_1States ++ ([nodeState6] ++ (group4_2States ++ [])))))) (codes := (readCodes 180 0x8641c70c708769c0870871c708786469c69c8661c71c7bab7a07a0bab1c71c78667a07a0bab087087866927866866087087bab9274974dc1c71c77973cf3c77971c71c74dc3cf1cf4dc08708779728f2877970870874dc28f08f7978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc087087a7ac33487a7a0870872dcc332dc00086678f2dcc7678f2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c78079268078071c71c70e4926d180a30870878078238078070870870a38230a3d17000907807866807807000807d17866c17a0f797a07807ba7807807797807a0fba780fd172dcc07807a7a8078072dc807d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group4_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group4_2 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))))

def nodeState7 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group7_0States : List Position := (readCodes 1 0x151).map (stepNumber 0xffffffffcccccccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffffffcccccccc target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 166, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffffffcccccccc target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 64 0x1c769c1c769c1c77a01c77a08238668239231c73c71c71cf4dc7977974dc7974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dcc660dc797ba77971c70a31c70e30a38230000a70a30a38667970a37972a32dc0a32dc4a31c769c1c769c087)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group3_1States : List Position := (readCodes 7 0xb41741541841b60860950).map (stepNumber 0xffffffffcccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_1 : verifiedNodes 0xffffffffcccccccc target 6 group3_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 1088, 2150], .cut 17 [2178], .cut 18 [133, 1120], .cut 12 [133, 1120], .cut 1 [2117, 1126], .cut 1 [2117, 3174], .cut 12 [133, 1120]] (by decide +kernel)

def nodeState8 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group8_0States : List Position := (readCodes 2 0xb40740).map (stepNumber 0xffffffffcccccccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffffffffcccccccc target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120], .cut 16 [100, 1088, 102]] (by decide +kernel)

def nodeState9 : Position := ([0xc0c0c0c0, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffffffcccccccc target 5 nodeState9 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x1c70a31c70e31c77a01c71d70a31d81d89231c729c1c72dc0a32dc2dc6ab78f78f1d8bbb1c73c71c71cf0a30ab0a32a31d8ba31d83d879768f0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group8_1States : List Position := (readCodes 5 0xb41841b31831a21).map (stepNumber 0xffffffffcccccccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_1 : verifiedNodes 0xffffffffcccccccc target 5 group8_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 166, 1152, 1160], .cut 6 [2117, 166, 1152, 1160], .cut 6 [2117, 166, 1152, 1160], .cut 19 [2117, 166, 1152, 1160], .cut 20 [130, 1094]] (by decide +kernel)

def nodeState10 : Position := ([0xc0c0c0c0, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffffffcccccccc target 5 nodeState10 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x29c2dc0a32dc4e41c70a31c70e31d878f78f4e61c778f1c71d70a378f78f9230dc7977972dc1c73c71c71cf0a37977972a37877874dc78f3dc0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
