import SignalPassGroup0

import SignalPassGroup1

import SignalPassGroup2

import SignalPassGroup3

import SignalPassGroup4

import SignalPassGroup5

import SignalPassGroup6

import SignalPassGroup7

import SignalPassGroup8

import SignalPassGroup9

import SignalPassGroup10

import SignalPassGroup11

import SignalPriceCase191

import SignalPriceSplit192

import SignalPriceSplit193

import SignalPriceCase194

import SignalPriceSplit195

import SignalPriceCase196

import SignalPriceSplit197

import SignalPriceCase198

import SignalPriceCase203

import SignalPriceCase204

import SignalPriceCase214

import SignalPriceCase215

import SignalPriceCase216

import SignalPriceCase226

import SignalPriceCase228

import SignalPriceCase229

import SignalPriceSplit230

import SignalPriceCase231

import SignalPriceCase232

import SignalPriceSplit233

import SignalPriceCase234

import SignalPriceCase235

import SignalPriceCase236

import SignalPriceCase240

import SignalPriceCase241

import SignalPriceSplit242

import SignalPriceCase243

import SignalPriceCase244

import SignalPriceSplit245

import SignalPriceCase246

import SignalPriceCase247

import SignalPriceSplit248

import SignalPriceCase249

import SignalPriceCase250

import SignalPriceCase251

import SignalPriceCase252

import SignalPriceCase253

import SignalPriceCase254

import SignalPriceCase275

import SignalPriceCase276

import SignalPriceCase277

import SignalPriceCase278

import SignalPriceCase279

import SignalPriceCase280

import SignalPriceCase287

import SignalPriceCase288

import SignalPriceCase289

import SignalPriceCase290

import SignalPriceCase291

import SignalPriceCase292

import SignalPriceCase293

import SignalPriceCase294

import SignalPriceCase295

import SignalPriceCase296

import SignalPriceCase297

import SignalPriceCase298

import SignalPriceCase299

import SignalPriceCase300

import SignalPriceCase301

import SignalPriceCase302

import FastRosterBridge

namespace MonotoneMatrix5577210073.SignalPrices

open RosterReplay StrongSignals PEqualNP.MonotoneSignalClosure

open PEqualNP.Outside.V_meta_124220__k18_search Group4.Fanout Target

set_option maxHeartbeats 0

set_option maxRecDepth 32000

def grade (family : List Pair) : Nat :=
  if someOrder 36 RosterReplay.table family [] && costCheck (projectFamily family) then family.length else 0

private def auditedGrade (row : List Pair × Certificate) : Nat :=
  if row.2.label && costCheck (projectFamily row.1) then row.1.length else 0

private theorem grades_eq_labels {rs : List (List Pair × Certificate)} (auditOk : rs.all audit = true) :
    rs.map (fun row => grade row.1) = rs.map auditedGrade := by
  apply List.map_congr_left
  rintro ⟨f,c⟩ member
  simp only [grade,auditedGrade,audit_correct (List.all_eq_true.mp auditOk _ member)]

private theorem mark0 : auditedGrade row0 = 4 := by
  change (if true && costCheck (projectFamily row0.1) then row0.1.length else 0) = 4
  rw [cost0]
  rfl

private theorem mark1 : auditedGrade row1 = 4 := by
  change (if true && costCheck (projectFamily row1.1) then row1.1.length else 0) = 4
  rw [cost1]
  rfl

private theorem mark2 : auditedGrade row2 = 4 := by
  change (if true && costCheck (projectFamily row2.1) then row2.1.length else 0) = 4
  rw [cost2]
  rfl

private theorem mark3 : auditedGrade row3 = 0 := rfl

private theorem mark4 : auditedGrade row4 = 0 := rfl

private theorem mark5 : auditedGrade row5 = 4 := by
  change (if true && costCheck (projectFamily row5.1) then row5.1.length else 0) = 4
  rw [cost5]
  rfl

private theorem mark6 : auditedGrade row6 = 0 := rfl

private theorem mark7 : auditedGrade row7 = 4 := by
  change (if true && costCheck (projectFamily row7.1) then row7.1.length else 0) = 4
  rw [cost7]
  rfl

private theorem mark8 : auditedGrade row8 = 0 := rfl

private theorem mark9 : auditedGrade row9 = 0 := rfl

private theorem mark10 : auditedGrade row10 = 4 := by
  change (if true && costCheck (projectFamily row10.1) then row10.1.length else 0) = 4
  rw [cost10]
  rfl

private theorem mark11 : auditedGrade row11 = 4 := by
  change (if true && costCheck (projectFamily row11.1) then row11.1.length else 0) = 4
  rw [cost11]
  rfl

private theorem mark12 : auditedGrade row12 = 4 := by
  change (if true && costCheck (projectFamily row12.1) then row12.1.length else 0) = 4
  rw [cost12]
  rfl

private theorem mark13 : auditedGrade row13 = 0 := rfl

private theorem mark14 : auditedGrade row14 = 4 := by
  change (if true && costCheck (projectFamily row14.1) then row14.1.length else 0) = 4
  rw [cost14]
  rfl

private theorem mark15 : auditedGrade row15 = 0 := rfl

private theorem mark16 : auditedGrade row16 = 0 := rfl

private theorem mark17 : auditedGrade row17 = 0 := rfl

private theorem mark18 : auditedGrade row18 = 4 := by
  change (if true && costCheck (projectFamily row18.1) then row18.1.length else 0) = 4
  rw [cost18]
  rfl

private theorem mark19 : auditedGrade row19 = 0 := rfl

private theorem mark20 : auditedGrade row20 = 4 := by
  change (if true && costCheck (projectFamily row20.1) then row20.1.length else 0) = 4
  rw [cost20]
  rfl

private theorem mark21 : auditedGrade row21 = 0 := rfl

private theorem mark22 : auditedGrade row22 = 4 := by
  change (if true && costCheck (projectFamily row22.1) then row22.1.length else 0) = 4
  rw [cost22]
  rfl

private theorem mark23 : auditedGrade row23 = 4 := by
  change (if true && costCheck (projectFamily row23.1) then row23.1.length else 0) = 4
  rw [cost23]
  rfl

private theorem mark24 : auditedGrade row24 = 0 := rfl

private theorem mark25 : auditedGrade row25 = 4 := by
  change (if true && costCheck (projectFamily row25.1) then row25.1.length else 0) = 4
  rw [cost25]
  rfl

private theorem mark26 : auditedGrade row26 = 4 := by
  change (if true && costCheck (projectFamily row26.1) then row26.1.length else 0) = 4
  rw [cost26]
  rfl

private theorem mark27 : auditedGrade row27 = 4 := by
  change (if true && costCheck (projectFamily row27.1) then row27.1.length else 0) = 4
  rw [cost27]
  rfl

private theorem mark28 : auditedGrade row28 = 0 := rfl

private theorem mark29 : auditedGrade row29 = 0 := rfl

private theorem mark30 : auditedGrade row30 = 4 := by
  change (if true && costCheck (projectFamily row30.1) then row30.1.length else 0) = 4
  rw [cost30]
  rfl

private theorem mark31 : auditedGrade row31 = 4 := by
  change (if true && costCheck (projectFamily row31.1) then row31.1.length else 0) = 4
  rw [cost31]
  rfl

private theorem mark32 : auditedGrade row32 = 0 := rfl

private theorem mark33 : auditedGrade row33 = 0 := rfl

private theorem mark34 : auditedGrade row34 = 4 := by
  change (if true && costCheck (projectFamily row34.1) then row34.1.length else 0) = 4
  rw [cost34]
  rfl

private theorem mark35 : auditedGrade row35 = 0 := rfl

private theorem mark36 : auditedGrade row36 = 4 := by
  change (if true && costCheck (projectFamily row36.1) then row36.1.length else 0) = 4
  rw [cost36]
  rfl

private theorem mark37 : auditedGrade row37 = 4 := by
  change (if true && costCheck (projectFamily row37.1) then row37.1.length else 0) = 4
  rw [cost37]
  rfl

private theorem mark38 : auditedGrade row38 = 4 := by
  change (if true && costCheck (projectFamily row38.1) then row38.1.length else 0) = 4
  rw [cost38]
  rfl

private theorem mark39 : auditedGrade row39 = 4 := by
  change (if true && costCheck (projectFamily row39.1) then row39.1.length else 0) = 4
  rw [cost39]
  rfl

private theorem mark40 : auditedGrade row40 = 0 := rfl

private theorem mark41 : auditedGrade row41 = 4 := by
  change (if true && costCheck (projectFamily row41.1) then row41.1.length else 0) = 4
  rw [cost41]
  rfl

private theorem mark42 : auditedGrade row42 = 0 := rfl

private theorem mark43 : auditedGrade row43 = 4 := by
  change (if true && costCheck (projectFamily row43.1) then row43.1.length else 0) = 4
  rw [cost43]
  rfl

private theorem mark44 : auditedGrade row44 = 0 := rfl

private theorem mark45 : auditedGrade row45 = 0 := rfl

private theorem mark46 : auditedGrade row46 = 0 := rfl

private theorem mark47 : auditedGrade row47 = 4 := by
  change (if true && costCheck (projectFamily row47.1) then row47.1.length else 0) = 4
  rw [cost47]
  rfl

private theorem mark48 : auditedGrade row48 = 0 := rfl

private theorem mark49 : auditedGrade row49 = 4 := by
  change (if true && costCheck (projectFamily row49.1) then row49.1.length else 0) = 4
  rw [cost49]
  rfl

private theorem mark50 : auditedGrade row50 = 0 := rfl

private theorem mark51 : auditedGrade row51 = 4 := by
  change (if true && costCheck (projectFamily row51.1) then row51.1.length else 0) = 4
  rw [cost51]
  rfl

private theorem mark52 : auditedGrade row52 = 0 := rfl

private theorem mark53 : auditedGrade row53 = 0 := rfl

private theorem mark54 : auditedGrade row54 = 4 := by
  change (if true && costCheck (projectFamily row54.1) then row54.1.length else 0) = 4
  rw [cost54]
  rfl

private theorem mark55 : auditedGrade row55 = 0 := rfl

private theorem mark56 : auditedGrade row56 = 4 := by
  change (if true && costCheck (projectFamily row56.1) then row56.1.length else 0) = 4
  rw [cost56]
  rfl

private theorem mark57 : auditedGrade row57 = 4 := by
  change (if true && costCheck (projectFamily row57.1) then row57.1.length else 0) = 4
  rw [cost57]
  rfl

private theorem mark58 : auditedGrade row58 = 0 := rfl

private theorem mark59 : auditedGrade row59 = 4 := by
  change (if true && costCheck (projectFamily row59.1) then row59.1.length else 0) = 4
  rw [cost59]
  rfl

private theorem mark60 : auditedGrade row60 = 4 := by
  change (if true && costCheck (projectFamily row60.1) then row60.1.length else 0) = 4
  rw [cost60]
  rfl

private theorem mark61 : auditedGrade row61 = 0 := rfl

private theorem mark62 : auditedGrade row62 = 4 := by
  change (if true && costCheck (projectFamily row62.1) then row62.1.length else 0) = 4
  rw [cost62]
  rfl

private theorem mark63 : auditedGrade row63 = 4 := by
  change (if true && costCheck (projectFamily row63.1) then row63.1.length else 0) = 4
  rw [cost63]
  rfl

private theorem mark64 : auditedGrade row64 = 0 := rfl

private theorem mark65 : auditedGrade row65 = 4 := by
  change (if true && costCheck (projectFamily row65.1) then row65.1.length else 0) = 4
  rw [cost65]
  rfl

private theorem mark66 : auditedGrade row66 = 0 := rfl

private theorem mark67 : auditedGrade row67 = 4 := by
  change (if true && costCheck (projectFamily row67.1) then row67.1.length else 0) = 4
  rw [cost67]
  rfl

private theorem mark68 : auditedGrade row68 = 4 := by
  change (if true && costCheck (projectFamily row68.1) then row68.1.length else 0) = 4
  rw [cost68]
  rfl

private theorem mark69 : auditedGrade row69 = 0 := rfl

private theorem mark70 : auditedGrade row70 = 0 := rfl

private theorem mark71 : auditedGrade row71 = 0 := rfl

private theorem mark72 : auditedGrade row72 = 4 := by
  change (if true && costCheck (projectFamily row72.1) then row72.1.length else 0) = 4
  rw [cost72]
  rfl

private theorem mark73 : auditedGrade row73 = 0 := rfl

private theorem mark74 : auditedGrade row74 = 4 := by
  change (if true && costCheck (projectFamily row74.1) then row74.1.length else 0) = 4
  rw [cost74]
  rfl

private theorem mark75 : auditedGrade row75 = 0 := rfl

private theorem mark76 : auditedGrade row76 = 4 := by
  change (if true && costCheck (projectFamily row76.1) then row76.1.length else 0) = 4
  rw [cost76]
  rfl

private theorem mark77 : auditedGrade row77 = 4 := by
  change (if true && costCheck (projectFamily row77.1) then row77.1.length else 0) = 4
  rw [cost77]
  rfl

private theorem mark78 : auditedGrade row78 = 0 := rfl

private theorem mark79 : auditedGrade row79 = 0 := rfl

private theorem mark80 : auditedGrade row80 = 4 := by
  change (if true && costCheck (projectFamily row80.1) then row80.1.length else 0) = 4
  rw [cost80]
  rfl

private theorem mark81 : auditedGrade row81 = 4 := by
  change (if true && costCheck (projectFamily row81.1) then row81.1.length else 0) = 4
  rw [cost81]
  rfl

private theorem mark82 : auditedGrade row82 = 4 := by
  change (if true && costCheck (projectFamily row82.1) then row82.1.length else 0) = 4
  rw [cost82]
  rfl

private theorem mark83 : auditedGrade row83 = 4 := by
  change (if true && costCheck (projectFamily row83.1) then row83.1.length else 0) = 4
  rw [cost83]
  rfl

private theorem mark84 : auditedGrade row84 = 0 := rfl

private theorem mark85 : auditedGrade row85 = 0 := rfl

private theorem mark86 : auditedGrade row86 = 4 := by
  change (if true && costCheck (projectFamily row86.1) then row86.1.length else 0) = 4
  rw [cost86]
  rfl

private theorem mark87 : auditedGrade row87 = 4 := by
  change (if true && costCheck (projectFamily row87.1) then row87.1.length else 0) = 4
  rw [cost87]
  rfl

private theorem mark88 : auditedGrade row88 = 0 := rfl

private theorem mark89 : auditedGrade row89 = 4 := by
  change (if true && costCheck (projectFamily row89.1) then row89.1.length else 0) = 4
  rw [cost89]
  rfl

private theorem mark90 : auditedGrade row90 = 0 := rfl

private theorem mark91 : auditedGrade row91 = 0 := rfl

private theorem mark92 : auditedGrade row92 = 4 := by
  change (if true && costCheck (projectFamily row92.1) then row92.1.length else 0) = 4
  rw [cost92]
  rfl

private theorem mark93 : auditedGrade row93 = 4 := by
  change (if true && costCheck (projectFamily row93.1) then row93.1.length else 0) = 4
  rw [cost93]
  rfl

private theorem mark94 : auditedGrade row94 = 0 := rfl

private theorem mark95 : auditedGrade row95 = 4 := by
  change (if true && costCheck (projectFamily row95.1) then row95.1.length else 0) = 4
  rw [cost95]
  rfl

private theorem mark96 : auditedGrade row96 = 0 := rfl

private theorem mark97 : auditedGrade row97 = 4 := by
  change (if true && costCheck (projectFamily row97.1) then row97.1.length else 0) = 4
  rw [cost97]
  rfl

private theorem mark98 : auditedGrade row98 = 0 := rfl

private theorem mark99 : auditedGrade row99 = 4 := by
  change (if true && costCheck (projectFamily row99.1) then row99.1.length else 0) = 4
  rw [cost99]
  rfl

private theorem mark100 : auditedGrade row100 = 4 := by
  change (if true && costCheck (projectFamily row100.1) then row100.1.length else 0) = 4
  rw [cost100]
  rfl

private theorem mark101 : auditedGrade row101 = 0 := rfl

private theorem mark102 : auditedGrade row102 = 0 := rfl

private theorem mark103 : auditedGrade row103 = 4 := by
  change (if true && costCheck (projectFamily row103.1) then row103.1.length else 0) = 4
  rw [cost103]
  rfl

private theorem mark104 : auditedGrade row104 = 4 := by
  change (if true && costCheck (projectFamily row104.1) then row104.1.length else 0) = 4
  rw [cost104]
  rfl

private theorem mark105 : auditedGrade row105 = 0 := rfl

private theorem mark106 : auditedGrade row106 = 0 := rfl

private theorem mark107 : auditedGrade row107 = 0 := rfl

private theorem mark108 : auditedGrade row108 = 4 := by
  change (if true && costCheck (projectFamily row108.1) then row108.1.length else 0) = 4
  rw [cost108]
  rfl

private theorem mark109 : auditedGrade row109 = 4 := by
  change (if true && costCheck (projectFamily row109.1) then row109.1.length else 0) = 4
  rw [cost109]
  rfl

private theorem mark110 : auditedGrade row110 = 4 := by
  change (if true && costCheck (projectFamily row110.1) then row110.1.length else 0) = 4
  rw [cost110]
  rfl

private theorem mark111 : auditedGrade row111 = 4 := by
  change (if true && costCheck (projectFamily row111.1) then row111.1.length else 0) = 4
  rw [cost111]
  rfl

private theorem mark112 : auditedGrade row112 = 0 := rfl

private theorem mark113 : auditedGrade row113 = 4 := by
  change (if true && costCheck (projectFamily row113.1) then row113.1.length else 0) = 4
  rw [cost113]
  rfl

private theorem mark114 : auditedGrade row114 = 0 := rfl

private theorem mark115 : auditedGrade row115 = 4 := by
  change (if true && costCheck (projectFamily row115.1) then row115.1.length else 0) = 4
  rw [cost115]
  rfl

private theorem mark116 : auditedGrade row116 = 0 := rfl

private theorem mark117 : auditedGrade row117 = 0 := rfl

private theorem mark118 : auditedGrade row118 = 0 := rfl

private theorem mark119 : auditedGrade row119 = 4 := by
  change (if true && costCheck (projectFamily row119.1) then row119.1.length else 0) = 4
  rw [cost119]
  rfl

private theorem mark120 : auditedGrade row120 = 4 := by
  change (if true && costCheck (projectFamily row120.1) then row120.1.length else 0) = 4
  rw [cost120]
  rfl

private theorem mark121 : auditedGrade row121 = 4 := by
  change (if true && costCheck (projectFamily row121.1) then row121.1.length else 0) = 4
  rw [cost121]
  rfl

private theorem mark122 : auditedGrade row122 = 0 := rfl

private theorem mark123 : auditedGrade row123 = 4 := by
  change (if true && costCheck (projectFamily row123.1) then row123.1.length else 0) = 4
  rw [cost123]
  rfl

private theorem mark124 : auditedGrade row124 = 0 := rfl

private theorem mark125 : auditedGrade row125 = 0 := rfl

private theorem mark126 : auditedGrade row126 = 4 := by
  change (if true && costCheck (projectFamily row126.1) then row126.1.length else 0) = 4
  rw [cost126]
  rfl

private theorem mark127 : auditedGrade row127 = 0 := rfl

private theorem mark128 : auditedGrade row128 = 4 := by
  change (if true && costCheck (projectFamily row128.1) then row128.1.length else 0) = 4
  rw [cost128]
  rfl

private theorem mark129 : auditedGrade row129 = 0 := rfl

private theorem mark130 : auditedGrade row130 = 0 := rfl

private theorem mark131 : auditedGrade row131 = 0 := rfl

private theorem mark132 : auditedGrade row132 = 4 := by
  change (if true && costCheck (projectFamily row132.1) then row132.1.length else 0) = 4
  rw [cost132]
  rfl

private theorem mark133 : auditedGrade row133 = 4 := by
  change (if true && costCheck (projectFamily row133.1) then row133.1.length else 0) = 4
  rw [cost133]
  rfl

private theorem mark134 : auditedGrade row134 = 4 := by
  change (if true && costCheck (projectFamily row134.1) then row134.1.length else 0) = 4
  rw [cost134]
  rfl

private theorem mark135 : auditedGrade row135 = 4 := by
  change (if true && costCheck (projectFamily row135.1) then row135.1.length else 0) = 4
  rw [cost135]
  rfl

private theorem mark136 : auditedGrade row136 = 0 := rfl

private theorem mark137 : auditedGrade row137 = 0 := rfl

private theorem mark138 : auditedGrade row138 = 0 := rfl

private theorem mark139 : auditedGrade row139 = 0 := rfl

private theorem mark140 : auditedGrade row140 = 4 := by
  change (if true && costCheck (projectFamily row140.1) then row140.1.length else 0) = 4
  rw [cost140]
  rfl

private theorem mark141 : auditedGrade row141 = 0 := rfl

private theorem mark142 : auditedGrade row142 = 0 := rfl

private theorem mark143 : auditedGrade row143 = 0 := rfl

private theorem mark144 : auditedGrade row144 = 0 := rfl

private theorem mark145 : auditedGrade row145 = 0 := rfl

private theorem mark146 : auditedGrade row146 = 0 := rfl

private theorem mark147 : auditedGrade row147 = 0 := rfl

private theorem mark148 : auditedGrade row148 = 0 := rfl

private theorem mark149 : auditedGrade row149 = 4 := by
  change (if true && costCheck (projectFamily row149.1) then row149.1.length else 0) = 4
  rw [cost149]
  rfl

private theorem mark150 : auditedGrade row150 = 4 := by
  change (if true && costCheck (projectFamily row150.1) then row150.1.length else 0) = 4
  rw [cost150]
  rfl

private theorem mark151 : auditedGrade row151 = 4 := by
  change (if true && costCheck (projectFamily row151.1) then row151.1.length else 0) = 4
  rw [cost151]
  rfl

private theorem mark152 : auditedGrade row152 = 4 := by
  change (if true && costCheck (projectFamily row152.1) then row152.1.length else 0) = 4
  rw [cost152]
  rfl

private theorem mark153 : auditedGrade row153 = 0 := rfl

private theorem mark154 : auditedGrade row154 = 0 := rfl

private theorem mark155 : auditedGrade row155 = 0 := rfl

private theorem mark156 : auditedGrade row156 = 0 := rfl

private theorem mark157 : auditedGrade row157 = 0 := rfl

private theorem mark158 : auditedGrade row158 = 0 := rfl

private theorem mark159 : auditedGrade row159 = 4 := by
  change (if true && costCheck (projectFamily row159.1) then row159.1.length else 0) = 4
  rw [cost159]
  rfl

private theorem mark160 : auditedGrade row160 = 0 := rfl

private theorem mark161 : auditedGrade row161 = 0 := rfl

private theorem mark162 : auditedGrade row162 = 0 := rfl

private theorem mark163 : auditedGrade row163 = 0 := rfl

private theorem mark164 : auditedGrade row164 = 0 := rfl

private theorem mark165 : auditedGrade row165 = 0 := rfl

private theorem mark166 : auditedGrade row166 = 0 := rfl

private theorem mark167 : auditedGrade row167 = 0 := rfl

private theorem mark168 : auditedGrade row168 = 5 := by
  change (if true && costCheck (projectFamily row168.1) then row168.1.length else 0) = 5
  rw [cost168]
  rfl

private theorem mark169 : auditedGrade row169 = 5 := by
  change (if true && costCheck (projectFamily row169.1) then row169.1.length else 0) = 5
  rw [cost169]
  rfl

private theorem mark170 : auditedGrade row170 = 5 := by
  change (if true && costCheck (projectFamily row170.1) then row170.1.length else 0) = 5
  rw [cost170]
  rfl

private theorem mark171 : auditedGrade row171 = 5 := by
  change (if true && costCheck (projectFamily row171.1) then row171.1.length else 0) = 5
  rw [cost171]
  rfl

private theorem mark172 : auditedGrade row172 = 4 := by
  change (if true && costCheck (projectFamily row172.1) then row172.1.length else 0) = 4
  rw [cost172]
  rfl

private theorem mark173 : auditedGrade row173 = 4 := by
  change (if true && costCheck (projectFamily row173.1) then row173.1.length else 0) = 4
  rw [cost173]
  rfl

private theorem mark174 : auditedGrade row174 = 4 := by
  change (if true && costCheck (projectFamily row174.1) then row174.1.length else 0) = 4
  rw [cost174]
  rfl

private theorem mark175 : auditedGrade row175 = 5 := by
  change (if true && costCheck (projectFamily row175.1) then row175.1.length else 0) = 5
  rw [cost175]
  rfl

private theorem mark176 : auditedGrade row176 = 5 := by
  change (if true && costCheck (projectFamily row176.1) then row176.1.length else 0) = 5
  rw [cost176]
  rfl

private theorem mark177 : auditedGrade row177 = 0 := rfl

private theorem mark178 : auditedGrade row178 = 5 := by
  change (if true && costCheck (projectFamily row178.1) then row178.1.length else 0) = 5
  rw [cost178]
  rfl

private theorem mark179 : auditedGrade row179 = 5 := by
  change (if true && costCheck (projectFamily row179.1) then row179.1.length else 0) = 5
  rw [cost179]
  rfl

private theorem mark180 : auditedGrade row180 = 5 := by
  change (if true && costCheck (projectFamily row180.1) then row180.1.length else 0) = 5
  rw [cost180]
  rfl

private theorem mark181 : auditedGrade row181 = 5 := by
  change (if true && costCheck (projectFamily row181.1) then row181.1.length else 0) = 5
  rw [cost181]
  rfl

private theorem mark182 : auditedGrade row182 = 5 := by
  change (if true && costCheck (projectFamily row182.1) then row182.1.length else 0) = 5
  rw [cost182]
  rfl

private theorem mark183 : auditedGrade row183 = 5 := by
  change (if true && costCheck (projectFamily row183.1) then row183.1.length else 0) = 5
  rw [cost183]
  rfl

private theorem mark184 : auditedGrade row184 = 4 := by
  change (if true && costCheck (projectFamily row184.1) then row184.1.length else 0) = 4
  rw [cost184]
  rfl

private theorem mark185 : auditedGrade row185 = 4 := by
  change (if true && costCheck (projectFamily row185.1) then row185.1.length else 0) = 4
  rw [cost185]
  rfl

private theorem mark186 : auditedGrade row186 = 4 := by
  change (if true && costCheck (projectFamily row186.1) then row186.1.length else 0) = 4
  rw [cost186]
  rfl

private theorem mark187 : auditedGrade row187 = 4 := by
  change (if true && costCheck (projectFamily row187.1) then row187.1.length else 0) = 4
  rw [cost187]
  rfl

private theorem mark188 : auditedGrade row188 = 4 := by
  change (if true && costCheck (projectFamily row188.1) then row188.1.length else 0) = 4
  rw [cost188]
  rfl

private theorem mark189 : auditedGrade row189 = 4 := by
  change (if true && costCheck (projectFamily row189.1) then row189.1.length else 0) = 4
  rw [cost189]
  rfl

private theorem mark190 : auditedGrade row190 = 4 := by
  change (if true && costCheck (projectFamily row190.1) then row190.1.length else 0) = 4
  rw [cost190]
  rfl

private theorem mark191 : auditedGrade row191 = 0 := by
  change (if true && costCheck (projectFamily row191.1) then row191.1.length else 0) = 0
  rw [cost191]
  rfl

private theorem mark192 : auditedGrade row192 = 0 := by
  change (if true && costCheck (projectFamily row192.1) then row192.1.length else 0) = 0
  rw [cost192]
  rfl

private theorem mark193 : auditedGrade row193 = 0 := by
  change (if true && costCheck (projectFamily row193.1) then row193.1.length else 0) = 0
  rw [cost193]
  rfl

private theorem mark194 : auditedGrade row194 = 0 := by
  change (if true && costCheck (projectFamily row194.1) then row194.1.length else 0) = 0
  rw [cost194]
  rfl

private theorem mark195 : auditedGrade row195 = 0 := by
  change (if true && costCheck (projectFamily row195.1) then row195.1.length else 0) = 0
  rw [cost195]
  rfl

private theorem mark196 : auditedGrade row196 = 0 := by
  change (if true && costCheck (projectFamily row196.1) then row196.1.length else 0) = 0
  rw [cost196]
  rfl

private theorem mark197 : auditedGrade row197 = 0 := by
  change (if true && costCheck (projectFamily row197.1) then row197.1.length else 0) = 0
  rw [cost197]
  rfl

private theorem mark198 : auditedGrade row198 = 0 := by
  change (if true && costCheck (projectFamily row198.1) then row198.1.length else 0) = 0
  rw [cost198]
  rfl

private theorem mark199 : auditedGrade row199 = 0 := rfl

private theorem mark200 : auditedGrade row200 = 0 := rfl

private theorem mark201 : auditedGrade row201 = 0 := rfl

private theorem mark202 : auditedGrade row202 = 0 := rfl

private theorem mark203 : auditedGrade row203 = 0 := by
  change (if true && costCheck (projectFamily row203.1) then row203.1.length else 0) = 0
  rw [cost203]
  rfl

private theorem mark204 : auditedGrade row204 = 0 := by
  change (if true && costCheck (projectFamily row204.1) then row204.1.length else 0) = 0
  rw [cost204]
  rfl

private theorem mark205 : auditedGrade row205 = 0 := rfl

private theorem mark206 : auditedGrade row206 = 0 := rfl

private theorem mark207 : auditedGrade row207 = 0 := rfl

private theorem mark208 : auditedGrade row208 = 0 := rfl

private theorem mark209 : auditedGrade row209 = 5 := by
  change (if true && costCheck (projectFamily row209.1) then row209.1.length else 0) = 5
  rw [cost209]
  rfl

private theorem mark210 : auditedGrade row210 = 5 := by
  change (if true && costCheck (projectFamily row210.1) then row210.1.length else 0) = 5
  rw [cost210]
  rfl

private theorem mark211 : auditedGrade row211 = 5 := by
  change (if true && costCheck (projectFamily row211.1) then row211.1.length else 0) = 5
  rw [cost211]
  rfl

private theorem mark212 : auditedGrade row212 = 5 := by
  change (if true && costCheck (projectFamily row212.1) then row212.1.length else 0) = 5
  rw [cost212]
  rfl

private theorem mark213 : auditedGrade row213 = 0 := rfl

private theorem mark214 : auditedGrade row214 = 0 := by
  change (if true && costCheck (projectFamily row214.1) then row214.1.length else 0) = 0
  rw [cost214]
  rfl

private theorem mark215 : auditedGrade row215 = 0 := by
  change (if true && costCheck (projectFamily row215.1) then row215.1.length else 0) = 0
  rw [cost215]
  rfl

private theorem mark216 : auditedGrade row216 = 0 := by
  change (if true && costCheck (projectFamily row216.1) then row216.1.length else 0) = 0
  rw [cost216]
  rfl

private theorem mark217 : auditedGrade row217 = 0 := rfl

private theorem mark218 : auditedGrade row218 = 5 := by
  change (if true && costCheck (projectFamily row218.1) then row218.1.length else 0) = 5
  rw [cost218]
  rfl

private theorem mark219 : auditedGrade row219 = 0 := rfl

private theorem mark220 : auditedGrade row220 = 5 := by
  change (if true && costCheck (projectFamily row220.1) then row220.1.length else 0) = 5
  rw [cost220]
  rfl

private theorem mark221 : auditedGrade row221 = 0 := rfl

private theorem mark222 : auditedGrade row222 = 0 := rfl

private theorem mark223 : auditedGrade row223 = 0 := rfl

private theorem mark224 : auditedGrade row224 = 5 := by
  change (if true && costCheck (projectFamily row224.1) then row224.1.length else 0) = 5
  rw [cost224]
  rfl

private theorem mark225 : auditedGrade row225 = 0 := rfl

private theorem mark226 : auditedGrade row226 = 0 := by
  change (if true && costCheck (projectFamily row226.1) then row226.1.length else 0) = 0
  rw [cost226]
  rfl

private theorem mark227 : auditedGrade row227 = 0 := rfl

private theorem mark228 : auditedGrade row228 = 0 := by
  change (if true && costCheck (projectFamily row228.1) then row228.1.length else 0) = 0
  rw [cost228]
  rfl

private theorem mark229 : auditedGrade row229 = 0 := by
  change (if true && costCheck (projectFamily row229.1) then row229.1.length else 0) = 0
  rw [cost229]
  rfl

private theorem mark230 : auditedGrade row230 = 0 := by
  change (if true && costCheck (projectFamily row230.1) then row230.1.length else 0) = 0
  rw [cost230]
  rfl

private theorem mark231 : auditedGrade row231 = 0 := by
  change (if true && costCheck (projectFamily row231.1) then row231.1.length else 0) = 0
  rw [cost231]
  rfl

private theorem mark232 : auditedGrade row232 = 0 := by
  change (if true && costCheck (projectFamily row232.1) then row232.1.length else 0) = 0
  rw [cost232]
  rfl

private theorem mark233 : auditedGrade row233 = 0 := by
  change (if true && costCheck (projectFamily row233.1) then row233.1.length else 0) = 0
  rw [cost233]
  rfl

private theorem mark234 : auditedGrade row234 = 0 := by
  change (if true && costCheck (projectFamily row234.1) then row234.1.length else 0) = 0
  rw [cost234]
  rfl

private theorem mark235 : auditedGrade row235 = 0 := by
  change (if true && costCheck (projectFamily row235.1) then row235.1.length else 0) = 0
  rw [cost235]
  rfl

private theorem mark236 : auditedGrade row236 = 0 := by
  change (if true && costCheck (projectFamily row236.1) then row236.1.length else 0) = 0
  rw [cost236]
  rfl

private theorem mark237 : auditedGrade row237 = 0 := rfl

private theorem mark238 : auditedGrade row238 = 0 := rfl

private theorem mark239 : auditedGrade row239 = 0 := rfl

private theorem mark240 : auditedGrade row240 = 0 := by
  change (if true && costCheck (projectFamily row240.1) then row240.1.length else 0) = 0
  rw [cost240]
  rfl

private theorem mark241 : auditedGrade row241 = 0 := by
  change (if true && costCheck (projectFamily row241.1) then row241.1.length else 0) = 0
  rw [cost241]
  rfl

private theorem mark242 : auditedGrade row242 = 0 := by
  change (if true && costCheck (projectFamily row242.1) then row242.1.length else 0) = 0
  rw [cost242]
  rfl

private theorem mark243 : auditedGrade row243 = 0 := by
  change (if true && costCheck (projectFamily row243.1) then row243.1.length else 0) = 0
  rw [cost243]
  rfl

private theorem mark244 : auditedGrade row244 = 0 := by
  change (if true && costCheck (projectFamily row244.1) then row244.1.length else 0) = 0
  rw [cost244]
  rfl

private theorem mark245 : auditedGrade row245 = 0 := by
  change (if true && costCheck (projectFamily row245.1) then row245.1.length else 0) = 0
  rw [cost245]
  rfl

private theorem mark246 : auditedGrade row246 = 0 := by
  change (if true && costCheck (projectFamily row246.1) then row246.1.length else 0) = 0
  rw [cost246]
  rfl

private theorem mark247 : auditedGrade row247 = 0 := by
  change (if true && costCheck (projectFamily row247.1) then row247.1.length else 0) = 0
  rw [cost247]
  rfl

private theorem mark248 : auditedGrade row248 = 0 := by
  change (if true && costCheck (projectFamily row248.1) then row248.1.length else 0) = 0
  rw [cost248]
  rfl

private theorem mark249 : auditedGrade row249 = 0 := by
  change (if true && costCheck (projectFamily row249.1) then row249.1.length else 0) = 0
  rw [cost249]
  rfl

private theorem mark250 : auditedGrade row250 = 0 := by
  change (if true && costCheck (projectFamily row250.1) then row250.1.length else 0) = 0
  rw [cost250]
  rfl

private theorem mark251 : auditedGrade row251 = 0 := by
  change (if true && costCheck (projectFamily row251.1) then row251.1.length else 0) = 0
  rw [cost251]
  rfl

private theorem mark252 : auditedGrade row252 = 0 := by
  change (if true && costCheck (projectFamily row252.1) then row252.1.length else 0) = 0
  rw [cost252]
  rfl

private theorem mark253 : auditedGrade row253 = 0 := by
  change (if true && costCheck (projectFamily row253.1) then row253.1.length else 0) = 0
  rw [cost253]
  rfl

private theorem mark254 : auditedGrade row254 = 0 := by
  change (if true && costCheck (projectFamily row254.1) then row254.1.length else 0) = 0
  rw [cost254]
  rfl

private theorem mark255 : auditedGrade row255 = 5 := by
  change (if true && costCheck (projectFamily row255.1) then row255.1.length else 0) = 5
  rw [cost255]
  rfl

private theorem mark256 : auditedGrade row256 = 5 := by
  change (if true && costCheck (projectFamily row256.1) then row256.1.length else 0) = 5
  rw [cost256]
  rfl

private theorem mark257 : auditedGrade row257 = 5 := by
  change (if true && costCheck (projectFamily row257.1) then row257.1.length else 0) = 5
  rw [cost257]
  rfl

private theorem mark258 : auditedGrade row258 = 5 := by
  change (if true && costCheck (projectFamily row258.1) then row258.1.length else 0) = 5
  rw [cost258]
  rfl

private theorem mark259 : auditedGrade row259 = 5 := by
  change (if true && costCheck (projectFamily row259.1) then row259.1.length else 0) = 5
  rw [cost259]
  rfl

private theorem mark260 : auditedGrade row260 = 5 := by
  change (if true && costCheck (projectFamily row260.1) then row260.1.length else 0) = 5
  rw [cost260]
  rfl

private theorem mark261 : auditedGrade row261 = 5 := by
  change (if true && costCheck (projectFamily row261.1) then row261.1.length else 0) = 5
  rw [cost261]
  rfl

private theorem mark262 : auditedGrade row262 = 5 := by
  change (if true && costCheck (projectFamily row262.1) then row262.1.length else 0) = 5
  rw [cost262]
  rfl

private theorem mark263 : auditedGrade row263 = 5 := by
  change (if true && costCheck (projectFamily row263.1) then row263.1.length else 0) = 5
  rw [cost263]
  rfl

private theorem mark264 : auditedGrade row264 = 5 := by
  change (if true && costCheck (projectFamily row264.1) then row264.1.length else 0) = 5
  rw [cost264]
  rfl

private theorem mark265 : auditedGrade row265 = 5 := by
  change (if true && costCheck (projectFamily row265.1) then row265.1.length else 0) = 5
  rw [cost265]
  rfl

private theorem mark266 : auditedGrade row266 = 5 := by
  change (if true && costCheck (projectFamily row266.1) then row266.1.length else 0) = 5
  rw [cost266]
  rfl

private theorem mark267 : auditedGrade row267 = 0 := rfl

private theorem mark268 : auditedGrade row268 = 0 := rfl

private theorem mark269 : auditedGrade row269 = 0 := rfl

private theorem mark270 : auditedGrade row270 = 0 := rfl

private theorem mark271 : auditedGrade row271 = 0 := rfl

private theorem mark272 : auditedGrade row272 = 0 := rfl

private theorem mark273 : auditedGrade row273 = 0 := rfl

private theorem mark274 : auditedGrade row274 = 0 := rfl

private theorem mark275 : auditedGrade row275 = 0 := by
  change (if true && costCheck (projectFamily row275.1) then row275.1.length else 0) = 0
  rw [cost275]
  rfl

private theorem mark276 : auditedGrade row276 = 0 := by
  change (if true && costCheck (projectFamily row276.1) then row276.1.length else 0) = 0
  rw [cost276]
  rfl

private theorem mark277 : auditedGrade row277 = 0 := by
  change (if true && costCheck (projectFamily row277.1) then row277.1.length else 0) = 0
  rw [cost277]
  rfl

private theorem mark278 : auditedGrade row278 = 0 := by
  change (if true && costCheck (projectFamily row278.1) then row278.1.length else 0) = 0
  rw [cost278]
  rfl

private theorem mark279 : auditedGrade row279 = 0 := by
  change (if true && costCheck (projectFamily row279.1) then row279.1.length else 0) = 0
  rw [cost279]
  rfl

private theorem mark280 : auditedGrade row280 = 0 := by
  change (if true && costCheck (projectFamily row280.1) then row280.1.length else 0) = 0
  rw [cost280]
  rfl

private theorem mark281 : auditedGrade row281 = 0 := rfl

private theorem mark282 : auditedGrade row282 = 0 := rfl

private theorem mark283 : auditedGrade row283 = 0 := rfl

private theorem mark284 : auditedGrade row284 = 0 := rfl

private theorem mark285 : auditedGrade row285 = 0 := rfl

private theorem mark286 : auditedGrade row286 = 0 := rfl

private theorem mark287 : auditedGrade row287 = 0 := by
  change (if true && costCheck (projectFamily row287.1) then row287.1.length else 0) = 0
  rw [cost287]
  rfl

private theorem mark288 : auditedGrade row288 = 0 := by
  change (if true && costCheck (projectFamily row288.1) then row288.1.length else 0) = 0
  rw [cost288]
  rfl

private theorem mark289 : auditedGrade row289 = 0 := by
  change (if true && costCheck (projectFamily row289.1) then row289.1.length else 0) = 0
  rw [cost289]
  rfl

private theorem mark290 : auditedGrade row290 = 0 := by
  change (if true && costCheck (projectFamily row290.1) then row290.1.length else 0) = 0
  rw [cost290]
  rfl

private theorem mark291 : auditedGrade row291 = 0 := by
  change (if true && costCheck (projectFamily row291.1) then row291.1.length else 0) = 0
  rw [cost291]
  rfl

private theorem mark292 : auditedGrade row292 = 0 := by
  change (if true && costCheck (projectFamily row292.1) then row292.1.length else 0) = 0
  rw [cost292]
  rfl

private theorem mark293 : auditedGrade row293 = 0 := by
  change (if true && costCheck (projectFamily row293.1) then row293.1.length else 0) = 0
  rw [cost293]
  rfl

private theorem mark294 : auditedGrade row294 = 0 := by
  change (if true && costCheck (projectFamily row294.1) then row294.1.length else 0) = 0
  rw [cost294]
  rfl

private theorem mark295 : auditedGrade row295 = 0 := by
  change (if true && costCheck (projectFamily row295.1) then row295.1.length else 0) = 0
  rw [cost295]
  rfl

private theorem mark296 : auditedGrade row296 = 0 := by
  change (if true && costCheck (projectFamily row296.1) then row296.1.length else 0) = 0
  rw [cost296]
  rfl

private theorem mark297 : auditedGrade row297 = 0 := by
  change (if true && costCheck (projectFamily row297.1) then row297.1.length else 0) = 0
  rw [cost297]
  rfl

private theorem mark298 : auditedGrade row298 = 0 := by
  change (if true && costCheck (projectFamily row298.1) then row298.1.length else 0) = 0
  rw [cost298]
  rfl

private theorem mark299 : auditedGrade row299 = 0 := by
  change (if true && costCheck (projectFamily row299.1) then row299.1.length else 0) = 0
  rw [cost299]
  rfl

private theorem mark300 : auditedGrade row300 = 0 := by
  change (if true && costCheck (projectFamily row300.1) then row300.1.length else 0) = 0
  rw [cost300]
  rfl

private theorem mark301 : auditedGrade row301 = 0 := by
  change (if true && costCheck (projectFamily row301.1) then row301.1.length else 0) = 0
  rw [cost301]
  rfl

private theorem mark302 : auditedGrade row302 = 0 := by
  change (if true && costCheck (projectFamily row302.1) then row302.1.length else 0) = 0
  rw [cost302]
  rfl

private theorem mark303 : auditedGrade row303 = 0 := rfl

private theorem mark304 : auditedGrade row304 = 0 := rfl

private theorem mark305 : auditedGrade row305 = 0 := rfl

private theorem mark306 : auditedGrade row306 = 0 := rfl

private theorem mark307 : auditedGrade row307 = 0 := rfl

private theorem mark308 : auditedGrade row308 = 0 := rfl

private theorem mark309 : auditedGrade row309 = 0 := rfl

private theorem mark310 : auditedGrade row310 = 0 := rfl

private theorem mark311 : auditedGrade row311 = 0 := rfl

private theorem mark312 : auditedGrade row312 = 0 := rfl

private theorem mark313 : auditedGrade row313 = 0 := rfl

private theorem mark314 : auditedGrade row314 = 0 := rfl

private theorem mark315 : auditedGrade row315 = 0 := rfl

private theorem mark316 : auditedGrade row316 = 0 := rfl

private theorem mark317 : auditedGrade row317 = 0 := rfl

private theorem mark318 : auditedGrade row318 = 0 := rfl

private theorem mark319 : auditedGrade row319 = 0 := rfl

private theorem mark320 : auditedGrade row320 = 0 := rfl

private theorem mark321 : auditedGrade row321 = 0 := rfl

private theorem mark322 : auditedGrade row322 = 0 := rfl

private theorem mark323 : auditedGrade row323 = 0 := rfl

private theorem mark324 : auditedGrade row324 = 0 := rfl

private theorem mark325 : auditedGrade row325 = 0 := rfl

private theorem mark326 : auditedGrade row326 = 0 := rfl

private theorem mark327 : auditedGrade row327 = 0 := rfl

private theorem mark328 : auditedGrade row328 = 0 := rfl

private theorem mark329 : auditedGrade row329 = 0 := rfl

private theorem mark330 : auditedGrade row330 = 0 := rfl

private theorem mark331 : auditedGrade row331 = 0 := rfl

private theorem mark332 : auditedGrade row332 = 0 := rfl

private theorem mark333 : auditedGrade row333 = 0 := rfl

private theorem mark334 : auditedGrade row334 = 0 := rfl

private theorem mark335 : auditedGrade row335 = 0 := rfl

private theorem mark336 : auditedGrade row336 = 0 := rfl

private theorem mark337 : auditedGrade row337 = 0 := rfl

private theorem mark338 : auditedGrade row338 = 0 := rfl

private theorem mark339 : auditedGrade row339 = 0 := rfl

private theorem mark340 : auditedGrade row340 = 0 := rfl

private theorem mark341 : auditedGrade row341 = 0 := rfl

private theorem mark342 : auditedGrade row342 = 0 := rfl

private theorem mark343 : auditedGrade row343 = 0 := rfl

private theorem mark344 : auditedGrade row344 = 0 := rfl

private theorem mark345 : auditedGrade row345 = 0 := rfl

private theorem mark346 : auditedGrade row346 = 0 := rfl

private theorem mark347 : auditedGrade row347 = 0 := rfl

private theorem mark348 : auditedGrade row348 = 0 := rfl

private theorem mark349 : auditedGrade row349 = 0 := rfl

private theorem mark350 : auditedGrade row350 = 0 := rfl

private theorem mark351 : auditedGrade row351 = 0 := rfl

private theorem mark352 : auditedGrade row352 = 0 := rfl

private theorem mark353 : auditedGrade row353 = 0 := rfl

private theorem mark354 : auditedGrade row354 = 0 := rfl

private theorem mark355 : auditedGrade row355 = 0 := rfl

private theorem mark356 : auditedGrade row356 = 0 := rfl

private theorem prices0 : batch0.map auditedGrade = [4,4,4,0,0,4,0,4] := by
  simp only [batch0,List.map_cons,List.map_nil,mark0,mark1,mark2,mark3,mark4,mark5,mark6,mark7]

private theorem prices1 : batch1.map auditedGrade = [0,0,4,4,4,0,4,0] := by
  simp only [batch1,List.map_cons,List.map_nil,mark8,mark9,mark10,mark11,mark12,mark13,mark14,mark15]

private theorem prices2 : batch2.map auditedGrade = [0,0,4,0,4,0,4,4] := by
  simp only [batch2,List.map_cons,List.map_nil,mark16,mark17,mark18,mark19,mark20,mark21,mark22,mark23]

private theorem prices3 : batch3.map auditedGrade = [0,4,4,4,0,0,4,4] := by
  simp only [batch3,List.map_cons,List.map_nil,mark24,mark25,mark26,mark27,mark28,mark29,mark30,mark31]

private theorem prices4 : batch4.map auditedGrade = [0,0,4,0,4,4,4,4] := by
  simp only [batch4,List.map_cons,List.map_nil,mark32,mark33,mark34,mark35,mark36,mark37,mark38,mark39]

private theorem prices5 : batch5.map auditedGrade = [0,4,0,4,0,0,0,4] := by
  simp only [batch5,List.map_cons,List.map_nil,mark40,mark41,mark42,mark43,mark44,mark45,mark46,mark47]

private theorem prices6 : batch6.map auditedGrade = [0,4,0,4,0,0,4,0] := by
  simp only [batch6,List.map_cons,List.map_nil,mark48,mark49,mark50,mark51,mark52,mark53,mark54,mark55]

private theorem prices7 : batch7.map auditedGrade = [4,4,0,4,4,0,4,4] := by
  simp only [batch7,List.map_cons,List.map_nil,mark56,mark57,mark58,mark59,mark60,mark61,mark62,mark63]

private theorem prices8 : batch8.map auditedGrade = [0,4,0,4,4,0,0,0] := by
  simp only [batch8,List.map_cons,List.map_nil,mark64,mark65,mark66,mark67,mark68,mark69,mark70,mark71]

private theorem prices9 : batch9.map auditedGrade = [4,0,4,0,4,4,0,0] := by
  simp only [batch9,List.map_cons,List.map_nil,mark72,mark73,mark74,mark75,mark76,mark77,mark78,mark79]

private theorem prices10 : batch10.map auditedGrade = [4,4,4,4,0,0,4,4] := by
  simp only [batch10,List.map_cons,List.map_nil,mark80,mark81,mark82,mark83,mark84,mark85,mark86,mark87]

private theorem prices11 : batch11.map auditedGrade = [0,4,0,0,4,4,0,4] := by
  simp only [batch11,List.map_cons,List.map_nil,mark88,mark89,mark90,mark91,mark92,mark93,mark94,mark95]

private theorem prices12 : batch12.map auditedGrade = [0,4,0,4,4,0,0,4] := by
  simp only [batch12,List.map_cons,List.map_nil,mark96,mark97,mark98,mark99,mark100,mark101,mark102,mark103]

private theorem prices13 : batch13.map auditedGrade = [4,0,0,0,4,4,4,4] := by
  simp only [batch13,List.map_cons,List.map_nil,mark104,mark105,mark106,mark107,mark108,mark109,mark110,mark111]

private theorem prices14 : batch14.map auditedGrade = [0,4,0,4,0,0,0,4] := by
  simp only [batch14,List.map_cons,List.map_nil,mark112,mark113,mark114,mark115,mark116,mark117,mark118,mark119]

private theorem prices15 : batch15.map auditedGrade = [4,4,0,4,0,0,4,0] := by
  simp only [batch15,List.map_cons,List.map_nil,mark120,mark121,mark122,mark123,mark124,mark125,mark126,mark127]

private theorem prices16 : batch16.map auditedGrade = [4,0,0,0,4,4,4,4] := by
  simp only [batch16,List.map_cons,List.map_nil,mark128,mark129,mark130,mark131,mark132,mark133,mark134,mark135]

private theorem prices17 : batch17.map auditedGrade = [0,0,0,0,4,0,0,0] := by
  simp only [batch17,List.map_cons,List.map_nil,mark136,mark137,mark138,mark139,mark140,mark141,mark142,mark143]

private theorem prices18 : batch18.map auditedGrade = [0,0,0,0,0,4,4,4] := by
  simp only [batch18,List.map_cons,List.map_nil,mark144,mark145,mark146,mark147,mark148,mark149,mark150,mark151]

private theorem prices19 : batch19.map auditedGrade = [4,0,0,0,0,0,0,4] := by
  simp only [batch19,List.map_cons,List.map_nil,mark152,mark153,mark154,mark155,mark156,mark157,mark158,mark159]

private theorem prices20 : batch20.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch20,List.map_cons,List.map_nil,mark160,mark161,mark162,mark163,mark164,mark165,mark166,mark167]

private theorem prices21 : batch21.map auditedGrade = [5,5,5,5,4,4,4,5] := by
  simp only [batch21,List.map_cons,List.map_nil,mark168,mark169,mark170,mark171,mark172,mark173,mark174,mark175]

private theorem prices22 : batch22.map auditedGrade = [5,0,5,5,5,5,5,5] := by
  simp only [batch22,List.map_cons,List.map_nil,mark176,mark177,mark178,mark179,mark180,mark181,mark182,mark183]

private theorem prices23 : batch23.map auditedGrade = [4,4,4,4,4,4,4,0] := by
  simp only [batch23,List.map_cons,List.map_nil,mark184,mark185,mark186,mark187,mark188,mark189,mark190,mark191]

private theorem prices24 : batch24.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch24,List.map_cons,List.map_nil,mark192,mark193,mark194,mark195,mark196,mark197,mark198,mark199]

private theorem prices25 : batch25.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch25,List.map_cons,List.map_nil,mark200,mark201,mark202,mark203,mark204,mark205,mark206,mark207]

private theorem prices26 : batch26.map auditedGrade = [0,5,5,5,5,0,0,0] := by
  simp only [batch26,List.map_cons,List.map_nil,mark208,mark209,mark210,mark211,mark212,mark213,mark214,mark215]

private theorem prices27 : batch27.map auditedGrade = [0,0,5,0,5,0,0,0] := by
  simp only [batch27,List.map_cons,List.map_nil,mark216,mark217,mark218,mark219,mark220,mark221,mark222,mark223]

private theorem prices28 : batch28.map auditedGrade = [5,0,0,0,0,0,0,0] := by
  simp only [batch28,List.map_cons,List.map_nil,mark224,mark225,mark226,mark227,mark228,mark229,mark230,mark231]

private theorem prices29 : batch29.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch29,List.map_cons,List.map_nil,mark232,mark233,mark234,mark235,mark236,mark237,mark238,mark239]

private theorem prices30 : batch30.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch30,List.map_cons,List.map_nil,mark240,mark241,mark242,mark243,mark244,mark245,mark246,mark247]

private theorem prices31 : batch31.map auditedGrade = [0,0,0,0,0,0,0,5] := by
  simp only [batch31,List.map_cons,List.map_nil,mark248,mark249,mark250,mark251,mark252,mark253,mark254,mark255]

private theorem prices32 : batch32.map auditedGrade = [5,5,5,5,5,5,5,5] := by
  simp only [batch32,List.map_cons,List.map_nil,mark256,mark257,mark258,mark259,mark260,mark261,mark262,mark263]

private theorem prices33 : batch33.map auditedGrade = [5,5,5,0,0,0,0,0] := by
  simp only [batch33,List.map_cons,List.map_nil,mark264,mark265,mark266,mark267,mark268,mark269,mark270,mark271]

private theorem prices34 : batch34.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch34,List.map_cons,List.map_nil,mark272,mark273,mark274,mark275,mark276,mark277,mark278,mark279]

private theorem prices35 : batch35.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch35,List.map_cons,List.map_nil,mark280,mark281,mark282,mark283,mark284,mark285,mark286,mark287]

private theorem prices36 : batch36.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch36,List.map_cons,List.map_nil,mark288,mark289,mark290,mark291,mark292,mark293,mark294,mark295]

private theorem prices37 : batch37.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch37,List.map_cons,List.map_nil,mark296,mark297,mark298,mark299,mark300,mark301,mark302,mark303]

private theorem prices38 : batch38.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch38,List.map_cons,List.map_nil,mark304,mark305,mark306,mark307,mark308,mark309,mark310,mark311]

private theorem prices39 : batch39.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch39,List.map_cons,List.map_nil,mark312,mark313,mark314,mark315,mark316,mark317,mark318,mark319]

private theorem prices40 : batch40.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch40,List.map_cons,List.map_nil,mark320,mark321,mark322,mark323,mark324,mark325,mark326,mark327]

private theorem prices41 : batch41.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch41,List.map_cons,List.map_nil,mark328,mark329,mark330,mark331,mark332,mark333,mark334,mark335]

private theorem prices42 : batch42.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch42,List.map_cons,List.map_nil,mark336,mark337,mark338,mark339,mark340,mark341,mark342,mark343]

private theorem prices43 : batch43.map auditedGrade = [0,0,0,0,0,0,0,0] := by
  simp only [batch43,List.map_cons,List.map_nil,mark344,mark345,mark346,mark347,mark348,mark349,mark350,mark351]

private theorem prices44 : batch44.map auditedGrade = [0,0,0,0,0] := by
  simp only [batch44,List.map_cons,List.map_nil,mark352,mark353,mark354,mark355,mark356]

private theorem previousAudit : tested.all audit = true := by
  simp only [tested,List.all_append,checkBatch0,checkBatch1,checkBatch2,checkBatch3,checkBatch4,checkBatch5,checkBatch6,checkBatch7,checkBatch8,checkBatch9,checkBatch10,checkBatch11,checkBatch12,checkBatch13,checkBatch14,checkBatch15,checkBatch16,checkBatch17,checkBatch18,checkBatch19,checkBatch20,checkBatch21,checkBatch22,checkBatch23,checkBatch24,checkBatch25,checkBatch26,checkBatch27,checkBatch28,checkBatch29,checkBatch30,checkBatch31,checkBatch32,checkBatch33,checkBatch34,checkBatch35,checkBatch36,checkBatch37,checkBatch38,checkBatch39,checkBatch40,checkBatch41,checkBatch42,checkBatch43,checkBatch44,Bool.and_self]

private theorem roster_grades : tested.map (fun row => grade row.1) = [4,4,4,0,0,4,0,4,0,0,4,4,4,0,4,0,0,0,4,0,4,0,4,4,0,4,4,4,0,0,4,4,0,0,4,0,4,4,4,4,0,4,0,4,0,0,0,4,0,4,0,4,0,0,4,0,4,4,0,4,4,0,4,4,0,4,0,4,4,0,0,0,4,0,4,0,4,4,0,0,4,4,4,4,0,0,4,4,0,4,0,0,4,4,0,4,0,4,0,4,4,0,0,4,4,0,0,0,4,4,4,4,0,4,0,4,0,0,0,4,4,4,0,4,0,0,4,0,4,0,0,0,4,4,4,4,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,4,4,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,5,5,5,5,4,4,4,5,5,0,5,5,5,5,5,5,4,4,4,4,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,0,0,0,0,0,5,0,5,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5,5,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  rw [grades_eq_labels previousAudit]
  simp only [tested,List.map_append,prices0,prices1,prices2,prices3,prices4,prices5,prices6,prices7,prices8,prices9,prices10,prices11,prices12,prices13,prices14,prices15,prices16,prices17,prices18,prices19,prices20,prices21,prices22,prices23,prices24,prices25,prices26,prices27,prices28,prices29,prices30,prices31,prices32,prices33,prices34,prices35,prices36,prices37,prices38,prices39,prices40,prices41,prices42,prices43,prices44]
  rfl

/-- On all 357 listed families, the two necessary tests retain 89 families of
four producers and 31 of five. Exactly 237 fail one or both tests. -/
theorem price_roster_counts :
    tested.length = 357 ∧ (verdicts tested).count true = 180 ∧
    let result := tested.map (fun row => grade row.1)
    result.countP (fun c => c > 0) = 120 ∧ result.count 0 = 237 ∧
      result.count 4 = 89 ∧ result.count 5 = 31 := by
  refine ⟨producer_test_counts.1,producer_test_counts.2.1,?_⟩
  dsimp only
  rw [roster_grades]
  decide +kernel

def retained : List (List Pair) := (tested.filter (fun row => grade row.1 != 0)).map Prod.fst

private theorem nonfull : tested.all (fun row => row.1.all (fun p => p.1 != fullWord && p.2 != fullWord)) = true := by
  decide +kernel

private theorem positive_lengths : tested.all (fun row => row.1.length > 0) = true := by decide +kernel

/-- A real normalized circuit with at most six excess uses and a listed
producer family belongs to the retained sublist. -/
theorem retained_of_realization {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (inj : Function.Injective K.wire) (bound : S.excess ≤ 6) (f : List Pair)
    (listed : f ∈ tested.map Prod.fst) (per : (ProducerWire.chronological K).Perm f) : f ∈ retained := by
  obtain ⟨⟨f',tag⟩,mem,same⟩ := List.mem_map.mp listed
  change f' = f at same
  subst f'
  have proper (p : Pair) (inside : p ∈ f) : p.1 ≠ fullWord ∧ p.2 ≠ fullWord := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp nonfull _ mem) p inside
    simpa using h
  have yes := FastGiven.necessary_family K f per
  have cost := necessary_cost K inj bound f per proper
  have nonempty := of_decide_eq_true (List.all_eq_true.mp positive_lengths _ mem)
  change 0 < f.length at nonempty
  have live : f ≠ [] := fun e => by simp [e] at nonempty
  have mark : grade f != 0 := by simp [grade,RosterReplay.table,yes,cost,live]
  exact List.mem_map.mpr ⟨(f,tag),List.mem_filter.mpr ⟨mem,mark⟩,rfl⟩

#print axioms price_roster_counts
#print axioms retained_of_realization
end MonotoneMatrix5577210073.SignalPrices
