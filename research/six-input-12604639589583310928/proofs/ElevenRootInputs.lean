import FastBranches
import InversionLower
import Floorffffffff0000ffffh8
import Floorffff0000ffffffffh8
import Floorffff000000000000h5
import Floor3300330033003300h6
import Floorffffffff00000000h6
import Floorffff00ffffff00ffh9
import Floorffffffffffff0000h8
import Floorff00ff00ff00ffh7
import Floorff000000ffh6
import Floorffff00ffffff00ffh8
import Floorffffff00ffffff00h9
import Floorff000000ff00h6
import Floor3030303030303030h6
import Floorf0f00000f0f0h5
import Floor30303030h4
import Floorf0000000f0h4
import Floorffffffff0f0f0f0fh7
import Floorf0fffff0f0fffffh8
import Floorf0f0f0fffffffffh7
import Floor555500005555h5
import Floorf0f0f0f0f0f0f0f0h6
import Floor30003000300030h4
import Floor3030303030303030h5
import Floor3333000033330000h4
import Floorffffffffh5
import Floor5555ffff5555ffffh9
import Floor3300330033003300h5
import Floorff00ff00ff00ffh6
import Floorffffffff00000000h5
import Floor5555555555555555h6
import Floorcccc0000cccch5
import Floor2222222222222222h4
import Floorc0c00000c0c0h4
import Floorc0c0c0c0c0c0c0c0h5
import Flooraaffaaffaaffaaffh7
import Floorffffff00ffffffh9
import Floorffff0000ffff0000h7
import Floorf0f0f0fffffffffh8
import Floorffff0f0fffff0f0fh8
import Floorfafafafafafafafah9
import Floor5555000055550000h5
import Floorffff0000ffff0000h5
import Floorf0fffff0f0fffffh9
import Floor4444444444444444h5
import Floor5555000055550000h4
import Floorcc00cc00cc00cc00h6
import Floorffff3333ffff3333h9
import Floor3333333333333333h7
import Floorcccc0000cccc0000h5
import Floorffffccccffffcccch9
import Floorffffaaaaffffaaaah8
import Floor5555555555555555h7
import Floorffff5555ffff5555h8
import Floor550000005500h4
import Flooraa00aa00aa00aah4
import Floor33333333h6
import Floor444400004444h4
import Floorcccc0000cccc0000h4
import Floor3300000033h4
import Flooraaaaffffaaaaffffh8
import Floorffffffffaaaaaaaah7
import Flooraaaaaaaaffffffffh8
import Floorffff0000ffffh7
import Floorffffffff0000ffffh9
import Floor330000003300h4
import Floor33003300h4
import Floorcc00cc00cc00cc00h7
import Floorf0f0fffff0f0ffffh9
import Floorcccccccch6
import Floor5050505050505050h4
import Floorffff0000ffffh8
import Floorff000000ff00h5
import Floorffffffffffffh9
import Floorffff0000ffffffffh9
import Floorffffffffff00ff00h9
import Floorff00ffffffffffh9
import Floorffffffff00ff00ffh9
import Floorff00ff00ffffffffh9
import Floorfffffffff0f0f0f0h9
import Floor33003300330033h5
import Floorffff000000000000h4
import Flooraaaaffffaaaaffffh9
import Floorf000f000f000f0h5
import Floorc0c0c0c0h4
import Floor5500550055005500h5
import Floor3000300030003000h4
import Floorff00ffffffffffh8
import Floor55ff55ff55ff55ffh9
import Floor5f5f5f5f5f5f5f5fh8
import Floorffffffffaaaaaaaah8
import Floor3f3f3f3f3f3f3f3fh8
import Floor55555555ffffffffh8
import Floorfff0fff0fff0fffh8
import Floor3f3f3f3f3f3f3f3fh9
import Floorffff00000000h4
import Floorcfcfcfcfcfcfcfcfh9
import Floorcc00cc00h4
import Floorff00ffffff00ffffh9
import Floorff0fff0fff0fff0fh9
import Floorffaaffaaffaaffaah9
import Floorff55ff55ff55ff55h9
import Floorf0f0f0f0ffffffffh9
import Floorffffffffcccccccch9
import Floorcccccccccccccccch8
import Floorff00ff0000000000h4
import Floor4400440044004400h4
import Floor3333333333333333h8
import Floorffffffff33333333h9
import Floorfffff0f0fffff0f0h9
import Floorc000c000c000c000h4
import Floorf5f5f5f5f5f5f5f5h9
import Flooraaffaaffaaffaaffh8
import Floorffffffff55555555h8
import Floorff00ff00ff00ff00h8
import Floorbbbbbbbbbbbbbbbbh9
import Floorbbbbbbbbbbbbbbbbh8
import Flooreeeeeeeeeeeeeeeeh9
import Floorfff0fff0fff0fff0h9
import Floorf0fff0fff0fff0ffh9
import Floor55555555ffffffffh9
import Floor5555ffff5555ffffh8
import Floor55ff55ff55ff55ffh8
import Floor7777777777777777h9
import Floorddddddddddddddddh9
import Floor3333ffff3333ffffh9
import Floorccccffffccccffffh9
import Floorf3f3f3f3f3f3f3f3h9
import Floorccffccffccffccffh9
import Floor33ff33ff33ff33ffh8
import Floor33ff33ff33ff33ffh9
import Floorffccffccffccffcch9
import Floorff33ff33ff33ff33h9
import Floorfcfcfcfcfcfcfcfch9

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def points (mask : Nat) : List Nat := (List.range 64).filter fun p => mask.testBit p

def priceList (tab : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (z,h) :: tail => LowU true z tab h ∧ priceList tab tail

lemma priceAt (t : Nat) (rs : List (Nat × Nat)) (h : priceList t rs) :
    ∀ row ∈ rs, LowU true row.1 t row.2 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with eq | more
    · exact eq ▸ h.1
    · exact ih h.2 _ more
def readCodes : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => (v &&& 4095) :: readCodes n (v >>> 12)


def floors : List (Nat × Nat) := [(0xffffffff0000ffff,8), (0xffff0000ffffffff,8), (0xffff000000000000,5), (0x3300330033003300,6), (0xffffffff00000000,6), (0xffff00ffffff00ff,9), (0xffffffffffff0000,8), (0xff00ff00ff00ff,7), (0xff000000ff,6), (0xffff00ffffff00ff,8), (0xffffff00ffffff00,9), (0xff000000ff00,6), (0x3030303030303030,6), (0xf0f00000f0f0,5), (0x30303030,4), (0xf0000000f0,4), (0xffffffff0f0f0f0f,7), (0xf0fffff0f0fffff,8), (0xf0f0f0fffffffff,7), (0x555500005555,5), (0xf0f0f0f0f0f0f0f0,6), (0x30003000300030,4), (0x3030303030303030,5), (0x3333000033330000,4), (0xffffffff,5), (0x5555ffff5555ffff,9), (0x3300330033003300,5), (0xff00ff00ff00ff,6), (0xffffffff00000000,5), (0x5555555555555555,6), (0xcccc0000cccc,5), (0x2222222222222222,4), (0xc0c00000c0c0,4), (0xc0c0c0c0c0c0c0c0,5), (0xaaffaaffaaffaaff,7), (0xffffff00ffffff,9), (0xffff0000ffff0000,7), (0xf0f0f0fffffffff,8), (0xffff0f0fffff0f0f,8), (0xfafafafafafafafa,9), (0x5555000055550000,5), (0xffff0000ffff0000,5), (0xf0fffff0f0fffff,9), (0x4444444444444444,5), (0x5555000055550000,4), (0xcc00cc00cc00cc00,6), (0xffff3333ffff3333,9), (0x3333333333333333,7), (0xcccc0000cccc0000,5), (0xffffccccffffcccc,9), (0xffffaaaaffffaaaa,8), (0x5555555555555555,7), (0xffff5555ffff5555,8), (0x550000005500,4), (0xaa00aa00aa00aa,4), (0x33333333,6), (0x444400004444,4), (0xcccc0000cccc0000,4), (0x3300000033,4), (0xaaaaffffaaaaffff,8), (0xffffffffaaaaaaaa,7), (0xaaaaaaaaffffffff,8), (0xffff0000ffff,7), (0xffffffff0000ffff,9), (0x330000003300,4), (0x33003300,4), (0xcc00cc00cc00cc00,7), (0xf0f0fffff0f0ffff,9), (0xcccccccc,6), (0x5050505050505050,4), (0xffff0000ffff,8), (0xff000000ff00,5), (0xffffffffffff,9), (0xffff0000ffffffff,9), (0xffffffffff00ff00,9), (0xff00ffffffffff,9), (0xffffffff00ff00ff,9), (0xff00ff00ffffffff,9), (0xfffffffff0f0f0f0,9), (0x33003300330033,5), (0xffff000000000000,4), (0xaaaaffffaaaaffff,9), (0xf000f000f000f0,5), (0xc0c0c0c0,4), (0x5500550055005500,5), (0x3000300030003000,4), (0xff00ffffffffff,8), (0x55ff55ff55ff55ff,9), (0x5f5f5f5f5f5f5f5f,8), (0xffffffffaaaaaaaa,8), (0x3f3f3f3f3f3f3f3f,8), (0x55555555ffffffff,8), (0xfff0fff0fff0fff,8), (0x3f3f3f3f3f3f3f3f,9), (0xffff00000000,4), (0xcfcfcfcfcfcfcfcf,9), (0xcc00cc00,4), (0xff00ffffff00ffff,9), (0xff0fff0fff0fff0f,9), (0xffaaffaaffaaffaa,9), (0xff55ff55ff55ff55,9), (0xf0f0f0f0ffffffff,9), (0xffffffffcccccccc,9), (0xcccccccccccccccc,8), (0xff00ff0000000000,4), (0x4400440044004400,4), (0x3333333333333333,8), (0xffffffff33333333,9), (0xfffff0f0fffff0f0,9), (0xc000c000c000c000,4), (0xf5f5f5f5f5f5f5f5,9), (0xaaffaaffaaffaaff,8), (0xffffffff55555555,8), (0xff00ff00ff00ff00,8), (0xbbbbbbbbbbbbbbbb,9), (0xbbbbbbbbbbbbbbbb,8), (0xeeeeeeeeeeeeeeee,9), (0xfff0fff0fff0fff0,9), (0xf0fff0fff0fff0ff,9), (0x55555555ffffffff,9), (0x5555ffff5555ffff,8), (0x55ff55ff55ff55ff,8), (0x7777777777777777,9), (0xdddddddddddddddd,9), (0x3333ffff3333ffff,9), (0xccccffffccccffff,9), (0xf3f3f3f3f3f3f3f3,9), (0xccffccffccffccff,9), (0x33ff33ff33ff33ff,8), (0x33ff33ff33ff33ff,9), (0xffccffccffccffcc,9), (0xff33ff33ff33ff33,9), (0xfcfcfcfcfcfcfcfc,9)]

set_option maxRecDepth 30000 in
lemma ready : priceList target floors := ⟨f_ffffffff0000ffff_8,⟨f_ffff0000ffffffff_8,⟨f_ffff000000000000_5,⟨f_3300330033003300_6,⟨f_ffffffff00000000_6,⟨f_ffff00ffffff00ff_9,⟨f_ffffffffffff0000_8,⟨f_ff00ff00ff00ff_7,⟨f_ff000000ff_6,⟨f_ffff00ffffff00ff_8,⟨f_ffffff00ffffff00_9,⟨f_ff000000ff00_6,⟨f_3030303030303030_6,⟨f_f0f00000f0f0_5,⟨f_30303030_4,⟨f_f0000000f0_4,⟨f_ffffffff0f0f0f0f_7,⟨f_f0fffff0f0fffff_8,⟨f_f0f0f0fffffffff_7,⟨f_555500005555_5,⟨f_f0f0f0f0f0f0f0f0_6,⟨f_30003000300030_4,⟨f_3030303030303030_5,⟨f_3333000033330000_4,⟨f_ffffffff_5,⟨f_5555ffff5555ffff_9,⟨f_3300330033003300_5,⟨f_ff00ff00ff00ff_6,⟨f_ffffffff00000000_5,⟨f_5555555555555555_6,⟨f_cccc0000cccc_5,⟨f_2222222222222222_4,⟨f_c0c00000c0c0_4,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_aaffaaffaaffaaff_7,⟨f_ffffff00ffffff_9,⟨f_ffff0000ffff0000_7,⟨f_f0f0f0fffffffff_8,⟨f_ffff0f0fffff0f0f_8,⟨f_fafafafafafafafa_9,⟨f_5555000055550000_5,⟨f_ffff0000ffff0000_5,⟨f_f0fffff0f0fffff_9,⟨f_4444444444444444_5,⟨f_5555000055550000_4,⟨f_cc00cc00cc00cc00_6,⟨f_ffff3333ffff3333_9,⟨f_3333333333333333_7,⟨f_cccc0000cccc0000_5,⟨f_ffffccccffffcccc_9,⟨f_ffffaaaaffffaaaa_8,⟨f_5555555555555555_7,⟨f_ffff5555ffff5555_8,⟨f_550000005500_4,⟨f_aa00aa00aa00aa_4,⟨f_33333333_6,⟨f_444400004444_4,⟨f_cccc0000cccc0000_4,⟨f_3300000033_4,⟨f_aaaaffffaaaaffff_8,⟨f_ffffffffaaaaaaaa_7,⟨f_aaaaaaaaffffffff_8,⟨f_ffff0000ffff_7,⟨f_ffffffff0000ffff_9,⟨f_330000003300_4,⟨f_33003300_4,⟨f_cc00cc00cc00cc00_7,⟨f_f0f0fffff0f0ffff_9,⟨f_cccccccc_6,⟨f_5050505050505050_4,⟨f_ffff0000ffff_8,⟨f_ff000000ff00_5,⟨f_ffffffffffff_9,⟨f_ffff0000ffffffff_9,⟨f_ffffffffff00ff00_9,⟨f_ff00ffffffffff_9,⟨f_ffffffff00ff00ff_9,⟨f_ff00ff00ffffffff_9,⟨f_fffffffff0f0f0f0_9,⟨f_33003300330033_5,⟨f_ffff000000000000_4,⟨f_aaaaffffaaaaffff_9,⟨f_f000f000f000f0_5,⟨f_c0c0c0c0_4,⟨f_5500550055005500_5,⟨f_3000300030003000_4,⟨f_ff00ffffffffff_8,⟨f_55ff55ff55ff55ff_9,⟨f_5f5f5f5f5f5f5f5f_8,⟨f_ffffffffaaaaaaaa_8,⟨f_3f3f3f3f3f3f3f3f_8,⟨f_55555555ffffffff_8,⟨f_fff0fff0fff0fff_8,⟨f_3f3f3f3f3f3f3f3f_9,⟨f_ffff00000000_4,⟨f_cfcfcfcfcfcfcfcf_9,⟨f_cc00cc00_4,⟨f_ff00ffffff00ffff_9,⟨f_ff0fff0fff0fff0f_9,⟨f_ffaaffaaffaaffaa_9,⟨f_ff55ff55ff55ff55_9,⟨f_f0f0f0f0ffffffff_9,⟨f_ffffffffcccccccc_9,⟨f_cccccccccccccccc_8,⟨f_ff00ff0000000000_4,⟨f_4400440044004400_4,⟨f_3333333333333333_8,⟨f_ffffffff33333333_9,⟨f_fffff0f0fffff0f0_9,⟨f_c000c000c000c000_4,⟨f_f5f5f5f5f5f5f5f5_9,⟨f_aaffaaffaaffaaff_8,⟨f_ffffffff55555555_8,⟨f_ff00ff00ff00ff00_8,⟨f_bbbbbbbbbbbbbbbb_9,⟨f_bbbbbbbbbbbbbbbb_8,⟨f_eeeeeeeeeeeeeeee_9,⟨f_fff0fff0fff0fff0_9,⟨f_f0fff0fff0fff0ff_9,⟨f_55555555ffffffff_9,⟨f_5555ffff5555ffff_8,⟨f_55ff55ff55ff55ff_8,⟨f_7777777777777777_9,⟨f_dddddddddddddddd_9,⟨f_3333ffff3333ffff_9,⟨f_ccccffffccccffff_9,⟨f_f3f3f3f3f3f3f3f3_9,⟨f_ccffccffccffccff_9,⟨f_33ff33ff33ff33ff_8,⟨f_33ff33ff33ff33ff_9,⟨f_ffccffccffccffcc_9,⟨f_ff33ff33ff33ff33_9,⟨f_fcfcfcfcfcfcfcfc_9,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma validPoints : ptsMaskOK true false 0xffffffffffffffff target 0x51135313550fafaf (points 0xaeecacecaaf05050) = true := by decide +kernel
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := priceAt target floors ready

end SixInput128114.RootEleven
