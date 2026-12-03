import SignalPriceRules

namespace MonotoneMatrix5577210073.SignalPrices
open RosterReplay StrongSignals PEqualNP.OrGateSynthesis
set_option maxHeartbeats 0
set_option maxRecDepth 32000


namespace Split197

private def basis : List Nat := [0,1,2,4,8,16,32,64,128,256,512,1024,2048]

private def menus : List Menu := [
  ⟨84,[0,4,16,20,64,68,80],1209239414263882238197777⟩,
  ⟨265,[0,1,8,9,256,257,264],29990151112464894614704885117250168133996926028400906086219514258049500576744195⟩,
  ⟨812,[0,4,8,12,32,36,40,44,256,260,264,268,288,292,296,300,512,516,520,524,544,548,552,556,768,772,776,780,800,804,808],1820367946959151762085596876532794763713192685909577936571025876678100520060281761468105184010343199058977391373595273245110480782864608220382380833845438017560935899483839717386271226590036428436424257455866256923461916351167427530166959608081⟩,
  ⟨1232,[0,16,64,80,128,144,192,208,1024,1040,1088,1104,1152,1168,1216],1128430269653700561556490563406897724969961930123366106373392031069773376800252520379963070053416412152408364699641047504891733276743787534440711333188504853938578016495937465674891224768976625488707802169179037014398784005463399911662348184787360575119631846844214822634598591317558758105703272473657021425952078692544032514480727452584979423045233180419594301538305⟩,
  ⟨1652,[0,4,16,20,32,36,48,52,64,68,80,84,96,100,112,116,512,516,528,532,544,548,560,564,576,580,592,596,608,612,624,628,1024,1028,1040,1044,1056,1060,1072,1076,1088,1092,1104,1108,1120,1124,1136,1140,1536,1540,1552,1556,1568,1572,1584,1588,1600,1604,1616,1620,1632,1636,1648],12518304090545795679580827571271064931759258310536755863185384614763884885828742604552060171553135034330919728628092874432093144106191428195071605329726790457522529202138768658701804195691597811507556598924864615511129991344814672901018176538677890256821899035584254999523624888858617448520056726141375827665876761292822435144982865520459204778764522180285114635978515213479387134240098039456368365194689995043339348037104845106272667208396760806727624152445850616718637073316493745039907230908433⟩,
  ⟨2256,[0,16,64,80,128,144,192,208,2048,2064,2112,2128,2176,2192,2240],202857134892728942948770286771926889550891700289825315526909891874861383929098549512498097433515881774415493069575917643518657901636194579437355228882696718735274260082564365188346251135977912272723342161856629175205556515211967198950714926512308673614108562913277431813685234303320929366583980763570788976960614513026720634060734447298342508746486175217965774868045274412010529759579155286749594815855556832213619943526426409054471207776125373428847017679829772804820868922196787080527379069465875144692870018064805216848734742901270122879900979258966137387139668218104119748522928227210899843935574193979863794658024605863330026643541843196311337908787356312945677930921985⟩]

private def words0 : List Nat := [9,20,80,84,265,812,1232,1652,2256]

private theorem bad0 : ¬ CanBuild basis words0 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words1 : List Nat := [9,20,84,144,265,812,1232,1652,2256]

private theorem bad1 : ¬ CanBuild basis words1 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words2 : List Nat := [9,20,84,192,265,812,1232,1652,2256]

private theorem bad2 : ¬ CanBuild basis words2 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words3 : List Nat := [9,20,84,265,812,1040,1232,1652,2256]

private theorem bad3 : ¬ CanBuild basis words3 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words4 : List Nat := [9,20,84,265,812,1088,1232,1652,2256]

private theorem bad4 : ¬ CanBuild basis words4 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words5 : List Nat := [9,20,84,265,812,1152,1232,1652,2256]

private theorem bad5 : ¬ CanBuild basis words5 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words6 : List Nat := [9,20,84,265,812,1232,1652,2256]

private theorem bad6 : ¬ CanBuild basis words6 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad0 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words6) (k' := words0) (by decide +kernel)).mp ok)
  · intro ok
    exact bad1 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words6) (k' := words1) (by decide +kernel)).mp ok)
  · intro ok
    exact bad2 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words6) (k' := words2) (by decide +kernel)).mp ok)
  · intro ok
    exact bad3 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words6) (k' := words3) (by decide +kernel)).mp ok)
  · intro ok
    exact bad4 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words6) (k' := words4) (by decide +kernel)).mp ok)
  · intro ok
    exact bad5 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words6) (k' := words5) (by decide +kernel)).mp ok)


private def words7 : List Nat := [20,80,84,257,265,812,1232,1652,2256]

private theorem bad7 : ¬ CanBuild basis words7 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words8 : List Nat := [20,84,144,257,265,812,1232,1652,2256]

private theorem bad8 : ¬ CanBuild basis words8 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words9 : List Nat := [20,84,192,257,265,812,1232,1652,2256]

private theorem bad9 : ¬ CanBuild basis words9 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words10 : List Nat := [20,84,257,265,812,1040,1232,1652,2256]

private theorem bad10 : ¬ CanBuild basis words10 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words11 : List Nat := [20,84,257,265,812,1088,1232,1652,2256]

private theorem bad11 : ¬ CanBuild basis words11 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words12 : List Nat := [20,84,257,265,812,1152,1232,1652,2256]

private theorem bad12 : ¬ CanBuild basis words12 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words13 : List Nat := [20,84,257,265,812,1232,1652,2256]

private theorem bad13 : ¬ CanBuild basis words13 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad7 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words13) (k' := words7) (by decide +kernel)).mp ok)
  · intro ok
    exact bad8 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words13) (k' := words8) (by decide +kernel)).mp ok)
  · intro ok
    exact bad9 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words13) (k' := words9) (by decide +kernel)).mp ok)
  · intro ok
    exact bad10 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words13) (k' := words10) (by decide +kernel)).mp ok)
  · intro ok
    exact bad11 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words13) (k' := words11) (by decide +kernel)).mp ok)
  · intro ok
    exact bad12 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words13) (k' := words12) (by decide +kernel)).mp ok)


private def words14 : List Nat := [20,80,84,264,265,812,1232,1652,2256]

private theorem bad14 : ¬ CanBuild basis words14 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words15 : List Nat := [20,84,144,264,265,812,1232,1652,2256]

private theorem bad15 : ¬ CanBuild basis words15 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words16 : List Nat := [20,84,192,264,265,812,1232,1652,2256]

private theorem bad16 : ¬ CanBuild basis words16 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words17 : List Nat := [20,84,264,265,812,1040,1232,1652,2256]

private theorem bad17 : ¬ CanBuild basis words17 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words18 : List Nat := [20,84,264,265,812,1088,1232,1652,2256]

private theorem bad18 : ¬ CanBuild basis words18 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words19 : List Nat := [20,84,264,265,812,1152,1232,1652,2256]

private theorem bad19 : ¬ CanBuild basis words19 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words20 : List Nat := [20,84,264,265,812,1232,1652,2256]

private theorem bad20 : ¬ CanBuild basis words20 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad14 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words20) (k' := words14) (by decide +kernel)).mp ok)
  · intro ok
    exact bad15 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words20) (k' := words15) (by decide +kernel)).mp ok)
  · intro ok
    exact bad16 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words20) (k' := words16) (by decide +kernel)).mp ok)
  · intro ok
    exact bad17 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words20) (k' := words17) (by decide +kernel)).mp ok)
  · intro ok
    exact bad18 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words20) (k' := words18) (by decide +kernel)).mp ok)
  · intro ok
    exact bad19 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words20) (k' := words19) (by decide +kernel)).mp ok)


private def words21 : List Nat := [20,84,265,812,1232,1652,2256]

private theorem bad21 : ¬ CanBuild basis words21 11 := by
  apply impossible_by_pivot (w:=265) (options:=[9,257,264]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · intro ok
    exact bad6 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 9 :: words21) (k' := words6) (by decide +kernel)).mp ok)
  · intro ok
    exact bad13 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 257 :: words21) (k' := words13) (by decide +kernel)).mp ok)
  · intro ok
    exact bad20 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 264 :: words21) (k' := words20) (by decide +kernel)).mp ok)


private def words22 : List Nat := [9,68,80,84,265,812,1232,1652,2256]

private theorem bad22 : ¬ CanBuild basis words22 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words23 : List Nat := [9,68,84,144,265,812,1232,1652,2256]

private theorem bad23 : ¬ CanBuild basis words23 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words24 : List Nat := [9,68,84,192,265,812,1232,1652,2256]

private theorem bad24 : ¬ CanBuild basis words24 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words25 : List Nat := [9,68,84,265,812,1040,1232,1652,2256]

private theorem bad25 : ¬ CanBuild basis words25 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words26 : List Nat := [9,68,84,265,812,1088,1232,1652,2256]

private theorem bad26 : ¬ CanBuild basis words26 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words27 : List Nat := [9,68,84,265,812,1152,1232,1652,2256]

private theorem bad27 : ¬ CanBuild basis words27 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words28 : List Nat := [9,68,84,265,812,1232,1652,2256]

private theorem bad28 : ¬ CanBuild basis words28 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad22 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words28) (k' := words22) (by decide +kernel)).mp ok)
  · intro ok
    exact bad23 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words28) (k' := words23) (by decide +kernel)).mp ok)
  · intro ok
    exact bad24 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words28) (k' := words24) (by decide +kernel)).mp ok)
  · intro ok
    exact bad25 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words28) (k' := words25) (by decide +kernel)).mp ok)
  · intro ok
    exact bad26 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words28) (k' := words26) (by decide +kernel)).mp ok)
  · intro ok
    exact bad27 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words28) (k' := words27) (by decide +kernel)).mp ok)


private def words29 : List Nat := [68,80,84,257,265,812,1232,1652,2256]

private theorem bad29 : ¬ CanBuild basis words29 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words30 : List Nat := [68,84,144,257,265,812,1232,1652,2256]

private theorem bad30 : ¬ CanBuild basis words30 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words31 : List Nat := [68,84,192,257,265,812,1232,1652,2256]

private theorem bad31 : ¬ CanBuild basis words31 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words32 : List Nat := [68,84,257,265,812,1040,1232,1652,2256]

private theorem bad32 : ¬ CanBuild basis words32 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words33 : List Nat := [68,84,257,265,812,1088,1232,1652,2256]

private theorem bad33 : ¬ CanBuild basis words33 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words34 : List Nat := [68,84,257,265,812,1152,1232,1652,2256]

private theorem bad34 : ¬ CanBuild basis words34 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words35 : List Nat := [68,84,257,265,812,1232,1652,2256]

private theorem bad35 : ¬ CanBuild basis words35 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad29 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words35) (k' := words29) (by decide +kernel)).mp ok)
  · intro ok
    exact bad30 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words35) (k' := words30) (by decide +kernel)).mp ok)
  · intro ok
    exact bad31 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words35) (k' := words31) (by decide +kernel)).mp ok)
  · intro ok
    exact bad32 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words35) (k' := words32) (by decide +kernel)).mp ok)
  · intro ok
    exact bad33 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words35) (k' := words33) (by decide +kernel)).mp ok)
  · intro ok
    exact bad34 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words35) (k' := words34) (by decide +kernel)).mp ok)


private def words36 : List Nat := [68,80,84,264,265,812,1232,1652,2256]

private theorem bad36 : ¬ CanBuild basis words36 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words37 : List Nat := [68,84,144,264,265,812,1232,1652,2256]

private theorem bad37 : ¬ CanBuild basis words37 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words38 : List Nat := [68,84,192,264,265,812,1232,1652,2256]

private theorem bad38 : ¬ CanBuild basis words38 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words39 : List Nat := [68,84,264,265,812,1040,1232,1652,2256]

private theorem bad39 : ¬ CanBuild basis words39 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words40 : List Nat := [68,84,264,265,812,1088,1232,1652,2256]

private theorem bad40 : ¬ CanBuild basis words40 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words41 : List Nat := [68,84,264,265,812,1152,1232,1652,2256]

private theorem bad41 : ¬ CanBuild basis words41 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words42 : List Nat := [68,84,264,265,812,1232,1652,2256]

private theorem bad42 : ¬ CanBuild basis words42 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad36 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words42) (k' := words36) (by decide +kernel)).mp ok)
  · intro ok
    exact bad37 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words42) (k' := words37) (by decide +kernel)).mp ok)
  · intro ok
    exact bad38 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words42) (k' := words38) (by decide +kernel)).mp ok)
  · intro ok
    exact bad39 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words42) (k' := words39) (by decide +kernel)).mp ok)
  · intro ok
    exact bad40 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words42) (k' := words40) (by decide +kernel)).mp ok)
  · intro ok
    exact bad41 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words42) (k' := words41) (by decide +kernel)).mp ok)


private def words43 : List Nat := [68,84,265,812,1232,1652,2256]

private theorem bad43 : ¬ CanBuild basis words43 11 := by
  apply impossible_by_pivot (w:=265) (options:=[9,257,264]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · intro ok
    exact bad28 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 9 :: words43) (k' := words28) (by decide +kernel)).mp ok)
  · intro ok
    exact bad35 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 257 :: words43) (k' := words35) (by decide +kernel)).mp ok)
  · intro ok
    exact bad42 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 264 :: words43) (k' := words42) (by decide +kernel)).mp ok)


private def words44 : List Nat := [9,80,84,144,265,812,1232,1652,2256]

private theorem bad44 : ¬ CanBuild basis words44 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words45 : List Nat := [9,80,84,192,265,812,1232,1652,2256]

private theorem bad45 : ¬ CanBuild basis words45 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words46 : List Nat := [9,80,84,208,265,812,1232,1652,2256]

private theorem bad46 : ¬ CanBuild basis words46 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words47 : List Nat := [9,80,84,265,812,1040,1232,1652,2256]

private theorem bad47 : ¬ CanBuild basis words47 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words48 : List Nat := [9,80,84,265,812,1088,1232,1652,2256]

private theorem bad48 : ¬ CanBuild basis words48 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words49 : List Nat := [9,80,84,265,812,1104,1232,1652,2256]

private theorem bad49 : ¬ CanBuild basis words49 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words50 : List Nat := [9,80,84,265,812,1152,1232,1652,2256]

private theorem bad50 : ¬ CanBuild basis words50 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words51 : List Nat := [9,80,84,265,812,1232,1652,2256]

private theorem bad51 : ¬ CanBuild basis words51 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[144,192,208,1040,1088,1104,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad44 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words51) (k' := words44) (by decide +kernel)).mp ok)
  · intro ok
    exact bad45 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words51) (k' := words45) (by decide +kernel)).mp ok)
  · intro ok
    exact bad46 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 208 :: words51) (k' := words46) (by decide +kernel)).mp ok)
  · intro ok
    exact bad47 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words51) (k' := words47) (by decide +kernel)).mp ok)
  · intro ok
    exact bad48 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words51) (k' := words48) (by decide +kernel)).mp ok)
  · intro ok
    exact bad49 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1104 :: words51) (k' := words49) (by decide +kernel)).mp ok)
  · intro ok
    exact bad50 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words51) (k' := words50) (by decide +kernel)).mp ok)


private def words52 : List Nat := [80,84,144,257,265,812,1232,1652,2256]

private theorem bad52 : ¬ CanBuild basis words52 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words53 : List Nat := [80,84,192,257,265,812,1232,1652,2256]

private theorem bad53 : ¬ CanBuild basis words53 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words54 : List Nat := [80,84,208,257,265,812,1232,1652,2256]

private theorem bad54 : ¬ CanBuild basis words54 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words55 : List Nat := [80,84,257,265,812,1040,1232,1652,2256]

private theorem bad55 : ¬ CanBuild basis words55 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words56 : List Nat := [80,84,257,265,812,1088,1232,1652,2256]

private theorem bad56 : ¬ CanBuild basis words56 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words57 : List Nat := [80,84,257,265,812,1104,1232,1652,2256]

private theorem bad57 : ¬ CanBuild basis words57 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words58 : List Nat := [80,84,257,265,812,1152,1232,1652,2256]

private theorem bad58 : ¬ CanBuild basis words58 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words59 : List Nat := [80,84,257,265,812,1232,1652,2256]

private theorem bad59 : ¬ CanBuild basis words59 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[144,192,208,1040,1088,1104,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad52 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words59) (k' := words52) (by decide +kernel)).mp ok)
  · intro ok
    exact bad53 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words59) (k' := words53) (by decide +kernel)).mp ok)
  · intro ok
    exact bad54 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 208 :: words59) (k' := words54) (by decide +kernel)).mp ok)
  · intro ok
    exact bad55 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words59) (k' := words55) (by decide +kernel)).mp ok)
  · intro ok
    exact bad56 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words59) (k' := words56) (by decide +kernel)).mp ok)
  · intro ok
    exact bad57 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1104 :: words59) (k' := words57) (by decide +kernel)).mp ok)
  · intro ok
    exact bad58 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words59) (k' := words58) (by decide +kernel)).mp ok)


private def words60 : List Nat := [80,84,144,264,265,812,1232,1652,2256]

private theorem bad60 : ¬ CanBuild basis words60 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words61 : List Nat := [80,84,192,264,265,812,1232,1652,2256]

private theorem bad61 : ¬ CanBuild basis words61 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words62 : List Nat := [80,84,208,264,265,812,1232,1652,2256]

private theorem bad62 : ¬ CanBuild basis words62 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words63 : List Nat := [80,84,264,265,812,1040,1232,1652,2256]

private theorem bad63 : ¬ CanBuild basis words63 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words64 : List Nat := [80,84,264,265,812,1088,1232,1652,2256]

private theorem bad64 : ¬ CanBuild basis words64 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words65 : List Nat := [80,84,264,265,812,1104,1232,1652,2256]

private theorem bad65 : ¬ CanBuild basis words65 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words66 : List Nat := [80,84,264,265,812,1152,1232,1652,2256]

private theorem bad66 : ¬ CanBuild basis words66 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words67 : List Nat := [80,84,264,265,812,1232,1652,2256]

private theorem bad67 : ¬ CanBuild basis words67 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[144,192,208,1040,1088,1104,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad60 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words67) (k' := words60) (by decide +kernel)).mp ok)
  · intro ok
    exact bad61 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words67) (k' := words61) (by decide +kernel)).mp ok)
  · intro ok
    exact bad62 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 208 :: words67) (k' := words62) (by decide +kernel)).mp ok)
  · intro ok
    exact bad63 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words67) (k' := words63) (by decide +kernel)).mp ok)
  · intro ok
    exact bad64 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words67) (k' := words64) (by decide +kernel)).mp ok)
  · intro ok
    exact bad65 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1104 :: words67) (k' := words65) (by decide +kernel)).mp ok)
  · intro ok
    exact bad66 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words67) (k' := words66) (by decide +kernel)).mp ok)


private def words68 : List Nat := [80,84,265,812,1232,1652,2256]

private theorem bad68 : ¬ CanBuild basis words68 11 := by
  apply impossible_by_pivot (w:=265) (options:=[9,257,264]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · intro ok
    exact bad51 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 9 :: words68) (k' := words51) (by decide +kernel)).mp ok)
  · intro ok
    exact bad59 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 257 :: words68) (k' := words59) (by decide +kernel)).mp ok)
  · intro ok
    exact bad67 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 264 :: words68) (k' := words67) (by decide +kernel)).mp ok)


private def words69 : List Nat := [84,265,812,1232,1652,2256]

private theorem bad69 : ¬ CanBuild basis words69 11 := by
  apply impossible_by_pivot (w:=84) (options:=[20,68,80]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · intro ok
    exact bad21 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 20 :: words69) (k' := words21) (by decide +kernel)).mp ok)
  · intro ok
    exact bad43 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 68 :: words69) (k' := words43) (by decide +kernel)).mp ok)
  · intro ok
    exact bad68 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words69) (k' := words68) (by decide +kernel)).mp ok)


theorem original : ¬ CanBuild (sources (projectFamily row197.1)) (requests (projectFamily row197.1)) (capacity (projectFamily row197.1)) := by
  rw [show capacity (projectFamily row197.1) = 11 by decide +kernel]
  intro yes
  apply bad69
  exact (canBuild_congr (s := sources (projectFamily row197.1)) (s' := basis) (k := requests (projectFamily row197.1)) (k' := words69) (by decide +kernel) (by decide +kernel)).mp yes

end Split197

theorem cost197 : costCheck (projectFamily row197.1) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact Split197.original ((full_budget_iff (List.nodup_dedup _)).mp yes)

#print axioms cost197

end MonotoneMatrix5577210073.SignalPrices

