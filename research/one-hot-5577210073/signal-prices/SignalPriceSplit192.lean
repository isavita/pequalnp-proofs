import SignalPriceRules

namespace MonotoneMatrix5577210073.SignalPrices
open RosterReplay StrongSignals PEqualNP.OrGateSynthesis
set_option maxHeartbeats 0
set_option maxRecDepth 32000


namespace Split192

private def basis : List Nat := [0,1,2,4,8,16,32,64,128,256,512,1024,2048]

private def menus : List Menu := [
  ⟨265,[0,1,8,9,256,257,264],29990151112464894614704885117250168133996926028400906086219514258049500576744195⟩,
  ⟨596,[0,4,16,20,64,68,80,84,512,516,528,532,576,580,592],16213249807766421536206149401579948012324274224857820882049033878388474438938257276348036275829476147920391564932029931101367536223361979418644512808785643416340026766112175751185⟩,
  ⟨812,[0,4,8,12,32,36,40,44,256,260,264,268,288,292,296,300,512,516,520,524,544,548,552,556,768,772,776,780,800,804,808],1820367946959151762085596876532794763713192685909577936571025876678100520060281761468105184010343199058977391373595273245110480782864608220382380833845438017560935899483839717386271226590036428436424257455866256923461916351167427530166959608081⟩,
  ⟨1232,[0,16,64,80,128,144,192,208,1024,1040,1088,1104,1152,1168,1216],1128430269653700561556490563406897724969961930123366106373392031069773376800252520379963070053416412152408364699641047504891733276743787534440711333188504853938578016495937465674891224768976625488707802169179037014398784005463399911662348184787360575119631846844214822634598591317558758105703272473657021425952078692544032514480727452584979423045233180419594301538305⟩,
  ⟨1652,[0,4,16,20,32,36,48,52,64,68,80,84,96,100,112,116,512,516,528,532,544,548,560,564,576,580,592,596,608,612,624,628,1024,1028,1040,1044,1056,1060,1072,1076,1088,1092,1104,1108,1120,1124,1136,1140,1536,1540,1552,1556,1568,1572,1584,1588,1600,1604,1616,1620,1632,1636,1648],12518304090545795679580827571271064931759258310536755863185384614763884885828742604552060171553135034330919728628092874432093144106191428195071605329726790457522529202138768658701804195691597811507556598924864615511129991344814672901018176538677890256821899035584254999523624888858617448520056726141375827665876761292822435144982865520459204778764522180285114635978515213479387134240098039456368365194689995043339348037104845106272667208396760806727624152445850616718637073316493745039907230908433⟩,
  ⟨2256,[0,16,64,80,128,144,192,208,2048,2064,2112,2128,2176,2192,2240],202857134892728942948770286771926889550891700289825315526909891874861383929098549512498097433515881774415493069575917643518657901636194579437355228882696718735274260082564365188346251135977912272723342161856629175205556515211967198950714926512308673614108562913277431813685234303320929366583980763570788976960614513026720634060734447298342508746486175217965774868045274412010529759579155286749594815855556832213619943526426409054471207776125373428847017679829772804820868922196787080527379069465875144692870018064805216848734742901270122879900979258966137387139668218104119748522928227210899843935574193979863794658024605863330026643541843196311337908787356312945677930921985⟩]

private def words0 : List Nat := [9,20,80,265,596,812,1232,1652,2256]

private theorem bad0 : ¬ CanBuild basis words0 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words1 : List Nat := [9,20,144,265,596,812,1232,1652,2256]

private theorem bad1 : ¬ CanBuild basis words1 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words2 : List Nat := [9,20,192,265,596,812,1232,1652,2256]

private theorem bad2 : ¬ CanBuild basis words2 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words3 : List Nat := [9,20,265,596,812,1040,1232,1652,2256]

private theorem bad3 : ¬ CanBuild basis words3 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words4 : List Nat := [9,20,265,596,812,1088,1232,1652,2256]

private theorem bad4 : ¬ CanBuild basis words4 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words5 : List Nat := [9,20,265,596,812,1152,1232,1652,2256]

private theorem bad5 : ¬ CanBuild basis words5 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words6 : List Nat := [9,20,265,596,812,1232,1652,2256]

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


private def words7 : List Nat := [9,68,80,265,596,812,1232,1652,2256]

private theorem bad7 : ¬ CanBuild basis words7 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words8 : List Nat := [9,68,144,265,596,812,1232,1652,2256]

private theorem bad8 : ¬ CanBuild basis words8 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words9 : List Nat := [9,68,192,265,596,812,1232,1652,2256]

private theorem bad9 : ¬ CanBuild basis words9 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words10 : List Nat := [9,68,265,596,812,1040,1232,1652,2256]

private theorem bad10 : ¬ CanBuild basis words10 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words11 : List Nat := [9,68,265,596,812,1088,1232,1652,2256]

private theorem bad11 : ¬ CanBuild basis words11 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words12 : List Nat := [9,68,265,596,812,1152,1232,1652,2256]

private theorem bad12 : ¬ CanBuild basis words12 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words13 : List Nat := [9,68,265,596,812,1232,1652,2256]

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


private def words14 : List Nat := [9,80,84,265,596,812,1232,1652,2256]

private theorem bad14 : ¬ CanBuild basis words14 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words15 : List Nat := [9,80,265,516,596,812,1232,1652,2256]

private theorem bad15 : ¬ CanBuild basis words15 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words16 : List Nat := [9,80,265,528,596,812,1232,1652,2256]

private theorem bad16 : ¬ CanBuild basis words16 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words17 : List Nat := [9,80,265,576,596,812,1232,1652,2256]

private theorem bad17 : ¬ CanBuild basis words17 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words18 : List Nat := [9,80,265,592,596,812,1232,1652,2256]

private theorem bad18 : ¬ CanBuild basis words18 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words19 : List Nat := [9,80,265,596,812,1232,1652,2256]

private theorem bad19 : ¬ CanBuild basis words19 11 := by
  apply impossible_by_pivot (w:=596) (options:=[20,68,84,516,528,576,592]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad0 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 20 :: words19) (k' := words0) (by decide +kernel)).mp ok)
  · intro ok
    exact bad7 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 68 :: words19) (k' := words7) (by decide +kernel)).mp ok)
  · intro ok
    exact bad14 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 84 :: words19) (k' := words14) (by decide +kernel)).mp ok)
  · intro ok
    exact bad15 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 516 :: words19) (k' := words15) (by decide +kernel)).mp ok)
  · intro ok
    exact bad16 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 528 :: words19) (k' := words16) (by decide +kernel)).mp ok)
  · intro ok
    exact bad17 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 576 :: words19) (k' := words17) (by decide +kernel)).mp ok)
  · intro ok
    exact bad18 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 592 :: words19) (k' := words18) (by decide +kernel)).mp ok)


private def words20 : List Nat := [9,144,265,516,596,812,1232,1652,2256]

private theorem bad20 : ¬ CanBuild basis words20 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words21 : List Nat := [9,192,265,516,596,812,1232,1652,2256]

private theorem bad21 : ¬ CanBuild basis words21 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words22 : List Nat := [9,265,516,596,812,1040,1232,1652,2256]

private theorem bad22 : ¬ CanBuild basis words22 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words23 : List Nat := [9,265,516,596,812,1088,1232,1652,2256]

private theorem bad23 : ¬ CanBuild basis words23 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words24 : List Nat := [9,265,516,596,812,1152,1232,1652,2256]

private theorem bad24 : ¬ CanBuild basis words24 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words25 : List Nat := [9,265,516,596,812,1232,1652,2256]

private theorem bad25 : ¬ CanBuild basis words25 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad15 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words25) (k' := words15) (by decide +kernel)).mp ok)
  · intro ok
    exact bad20 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words25) (k' := words20) (by decide +kernel)).mp ok)
  · intro ok
    exact bad21 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words25) (k' := words21) (by decide +kernel)).mp ok)
  · intro ok
    exact bad22 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words25) (k' := words22) (by decide +kernel)).mp ok)
  · intro ok
    exact bad23 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words25) (k' := words23) (by decide +kernel)).mp ok)
  · intro ok
    exact bad24 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words25) (k' := words24) (by decide +kernel)).mp ok)


private def words26 : List Nat := [9,144,265,528,596,812,1232,1652,2256]

private theorem bad26 : ¬ CanBuild basis words26 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words27 : List Nat := [9,192,265,528,596,812,1232,1652,2256]

private theorem bad27 : ¬ CanBuild basis words27 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words28 : List Nat := [9,265,528,596,812,1040,1232,1652,2256]

private theorem bad28 : ¬ CanBuild basis words28 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words29 : List Nat := [9,265,528,596,812,1088,1232,1652,2256]

private theorem bad29 : ¬ CanBuild basis words29 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words30 : List Nat := [9,265,528,596,812,1152,1232,1652,2256]

private theorem bad30 : ¬ CanBuild basis words30 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words31 : List Nat := [9,265,528,596,812,1232,1652,2256]

private theorem bad31 : ¬ CanBuild basis words31 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad16 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words31) (k' := words16) (by decide +kernel)).mp ok)
  · intro ok
    exact bad26 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words31) (k' := words26) (by decide +kernel)).mp ok)
  · intro ok
    exact bad27 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words31) (k' := words27) (by decide +kernel)).mp ok)
  · intro ok
    exact bad28 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words31) (k' := words28) (by decide +kernel)).mp ok)
  · intro ok
    exact bad29 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words31) (k' := words29) (by decide +kernel)).mp ok)
  · intro ok
    exact bad30 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words31) (k' := words30) (by decide +kernel)).mp ok)


private def words32 : List Nat := [9,144,265,576,596,812,1232,1652,2256]

private theorem bad32 : ¬ CanBuild basis words32 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words33 : List Nat := [9,192,265,576,596,812,1232,1652,2256]

private theorem bad33 : ¬ CanBuild basis words33 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words34 : List Nat := [9,265,576,596,812,1040,1232,1652,2256]

private theorem bad34 : ¬ CanBuild basis words34 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words35 : List Nat := [9,265,576,596,812,1088,1232,1652,2256]

private theorem bad35 : ¬ CanBuild basis words35 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words36 : List Nat := [9,265,576,596,812,1152,1232,1652,2256]

private theorem bad36 : ¬ CanBuild basis words36 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words37 : List Nat := [9,265,576,596,812,1232,1652,2256]

private theorem bad37 : ¬ CanBuild basis words37 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad17 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words37) (k' := words17) (by decide +kernel)).mp ok)
  · intro ok
    exact bad32 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words37) (k' := words32) (by decide +kernel)).mp ok)
  · intro ok
    exact bad33 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words37) (k' := words33) (by decide +kernel)).mp ok)
  · intro ok
    exact bad34 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words37) (k' := words34) (by decide +kernel)).mp ok)
  · intro ok
    exact bad35 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words37) (k' := words35) (by decide +kernel)).mp ok)
  · intro ok
    exact bad36 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words37) (k' := words36) (by decide +kernel)).mp ok)


private def words38 : List Nat := [9,265,596,812,1232,1652,2256]

private theorem bad38 : ¬ CanBuild basis words38 11 := by
  apply impossible_by_pivot (w:=596) (options:=[20,68,80,516,528,576]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad6 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 20 :: words38) (k' := words6) (by decide +kernel)).mp ok)
  · intro ok
    exact bad13 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 68 :: words38) (k' := words13) (by decide +kernel)).mp ok)
  · intro ok
    exact bad19 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words38) (k' := words19) (by decide +kernel)).mp ok)
  · intro ok
    exact bad25 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 516 :: words38) (k' := words25) (by decide +kernel)).mp ok)
  · intro ok
    exact bad31 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 528 :: words38) (k' := words31) (by decide +kernel)).mp ok)
  · intro ok
    exact bad37 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 576 :: words38) (k' := words37) (by decide +kernel)).mp ok)


private def words39 : List Nat := [20,80,257,265,596,812,1232,1652,2256]

private theorem bad39 : ¬ CanBuild basis words39 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words40 : List Nat := [20,144,257,265,596,812,1232,1652,2256]

private theorem bad40 : ¬ CanBuild basis words40 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words41 : List Nat := [20,192,257,265,596,812,1232,1652,2256]

private theorem bad41 : ¬ CanBuild basis words41 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words42 : List Nat := [20,257,265,596,812,1040,1232,1652,2256]

private theorem bad42 : ¬ CanBuild basis words42 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words43 : List Nat := [20,257,265,596,812,1088,1232,1652,2256]

private theorem bad43 : ¬ CanBuild basis words43 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words44 : List Nat := [20,257,265,596,812,1152,1232,1652,2256]

private theorem bad44 : ¬ CanBuild basis words44 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words45 : List Nat := [20,257,265,596,812,1232,1652,2256]

private theorem bad45 : ¬ CanBuild basis words45 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad39 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words45) (k' := words39) (by decide +kernel)).mp ok)
  · intro ok
    exact bad40 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words45) (k' := words40) (by decide +kernel)).mp ok)
  · intro ok
    exact bad41 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words45) (k' := words41) (by decide +kernel)).mp ok)
  · intro ok
    exact bad42 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words45) (k' := words42) (by decide +kernel)).mp ok)
  · intro ok
    exact bad43 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words45) (k' := words43) (by decide +kernel)).mp ok)
  · intro ok
    exact bad44 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words45) (k' := words44) (by decide +kernel)).mp ok)


private def words46 : List Nat := [68,80,257,265,596,812,1232,1652,2256]

private theorem bad46 : ¬ CanBuild basis words46 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words47 : List Nat := [68,144,257,265,596,812,1232,1652,2256]

private theorem bad47 : ¬ CanBuild basis words47 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words48 : List Nat := [68,192,257,265,596,812,1232,1652,2256]

private theorem bad48 : ¬ CanBuild basis words48 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words49 : List Nat := [68,257,265,596,812,1040,1232,1652,2256]

private theorem bad49 : ¬ CanBuild basis words49 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words50 : List Nat := [68,257,265,596,812,1088,1232,1652,2256]

private theorem bad50 : ¬ CanBuild basis words50 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words51 : List Nat := [68,257,265,596,812,1152,1232,1652,2256]

private theorem bad51 : ¬ CanBuild basis words51 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words52 : List Nat := [68,257,265,596,812,1232,1652,2256]

private theorem bad52 : ¬ CanBuild basis words52 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad46 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words52) (k' := words46) (by decide +kernel)).mp ok)
  · intro ok
    exact bad47 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words52) (k' := words47) (by decide +kernel)).mp ok)
  · intro ok
    exact bad48 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words52) (k' := words48) (by decide +kernel)).mp ok)
  · intro ok
    exact bad49 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words52) (k' := words49) (by decide +kernel)).mp ok)
  · intro ok
    exact bad50 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words52) (k' := words50) (by decide +kernel)).mp ok)
  · intro ok
    exact bad51 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words52) (k' := words51) (by decide +kernel)).mp ok)


private def words53 : List Nat := [80,84,257,265,596,812,1232,1652,2256]

private theorem bad53 : ¬ CanBuild basis words53 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words54 : List Nat := [80,257,265,516,596,812,1232,1652,2256]

private theorem bad54 : ¬ CanBuild basis words54 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words55 : List Nat := [80,257,265,528,596,812,1232,1652,2256]

private theorem bad55 : ¬ CanBuild basis words55 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words56 : List Nat := [80,257,265,576,596,812,1232,1652,2256]

private theorem bad56 : ¬ CanBuild basis words56 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words57 : List Nat := [80,257,265,592,596,812,1232,1652,2256]

private theorem bad57 : ¬ CanBuild basis words57 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words58 : List Nat := [80,257,265,596,812,1232,1652,2256]

private theorem bad58 : ¬ CanBuild basis words58 11 := by
  apply impossible_by_pivot (w:=596) (options:=[20,68,84,516,528,576,592]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad39 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 20 :: words58) (k' := words39) (by decide +kernel)).mp ok)
  · intro ok
    exact bad46 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 68 :: words58) (k' := words46) (by decide +kernel)).mp ok)
  · intro ok
    exact bad53 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 84 :: words58) (k' := words53) (by decide +kernel)).mp ok)
  · intro ok
    exact bad54 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 516 :: words58) (k' := words54) (by decide +kernel)).mp ok)
  · intro ok
    exact bad55 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 528 :: words58) (k' := words55) (by decide +kernel)).mp ok)
  · intro ok
    exact bad56 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 576 :: words58) (k' := words56) (by decide +kernel)).mp ok)
  · intro ok
    exact bad57 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 592 :: words58) (k' := words57) (by decide +kernel)).mp ok)


private def words59 : List Nat := [144,257,265,516,596,812,1232,1652,2256]

private theorem bad59 : ¬ CanBuild basis words59 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words60 : List Nat := [192,257,265,516,596,812,1232,1652,2256]

private theorem bad60 : ¬ CanBuild basis words60 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words61 : List Nat := [257,265,516,596,812,1040,1232,1652,2256]

private theorem bad61 : ¬ CanBuild basis words61 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words62 : List Nat := [257,265,516,596,812,1088,1232,1652,2256]

private theorem bad62 : ¬ CanBuild basis words62 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words63 : List Nat := [257,265,516,596,812,1152,1232,1652,2256]

private theorem bad63 : ¬ CanBuild basis words63 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words64 : List Nat := [257,265,516,596,812,1232,1652,2256]

private theorem bad64 : ¬ CanBuild basis words64 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad54 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words64) (k' := words54) (by decide +kernel)).mp ok)
  · intro ok
    exact bad59 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words64) (k' := words59) (by decide +kernel)).mp ok)
  · intro ok
    exact bad60 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words64) (k' := words60) (by decide +kernel)).mp ok)
  · intro ok
    exact bad61 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words64) (k' := words61) (by decide +kernel)).mp ok)
  · intro ok
    exact bad62 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words64) (k' := words62) (by decide +kernel)).mp ok)
  · intro ok
    exact bad63 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words64) (k' := words63) (by decide +kernel)).mp ok)


private def words65 : List Nat := [144,257,265,528,596,812,1232,1652,2256]

private theorem bad65 : ¬ CanBuild basis words65 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words66 : List Nat := [192,257,265,528,596,812,1232,1652,2256]

private theorem bad66 : ¬ CanBuild basis words66 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words67 : List Nat := [257,265,528,596,812,1040,1232,1652,2256]

private theorem bad67 : ¬ CanBuild basis words67 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words68 : List Nat := [257,265,528,596,812,1088,1232,1652,2256]

private theorem bad68 : ¬ CanBuild basis words68 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words69 : List Nat := [257,265,528,596,812,1152,1232,1652,2256]

private theorem bad69 : ¬ CanBuild basis words69 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words70 : List Nat := [257,265,528,596,812,1232,1652,2256]

private theorem bad70 : ¬ CanBuild basis words70 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad55 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words70) (k' := words55) (by decide +kernel)).mp ok)
  · intro ok
    exact bad65 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words70) (k' := words65) (by decide +kernel)).mp ok)
  · intro ok
    exact bad66 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words70) (k' := words66) (by decide +kernel)).mp ok)
  · intro ok
    exact bad67 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words70) (k' := words67) (by decide +kernel)).mp ok)
  · intro ok
    exact bad68 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words70) (k' := words68) (by decide +kernel)).mp ok)
  · intro ok
    exact bad69 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words70) (k' := words69) (by decide +kernel)).mp ok)


private def words71 : List Nat := [144,257,265,576,596,812,1232,1652,2256]

private theorem bad71 : ¬ CanBuild basis words71 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words72 : List Nat := [192,257,265,576,596,812,1232,1652,2256]

private theorem bad72 : ¬ CanBuild basis words72 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words73 : List Nat := [257,265,576,596,812,1040,1232,1652,2256]

private theorem bad73 : ¬ CanBuild basis words73 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words74 : List Nat := [257,265,576,596,812,1088,1232,1652,2256]

private theorem bad74 : ¬ CanBuild basis words74 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words75 : List Nat := [257,265,576,596,812,1152,1232,1652,2256]

private theorem bad75 : ¬ CanBuild basis words75 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words76 : List Nat := [257,265,576,596,812,1232,1652,2256]

private theorem bad76 : ¬ CanBuild basis words76 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad56 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words76) (k' := words56) (by decide +kernel)).mp ok)
  · intro ok
    exact bad71 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words76) (k' := words71) (by decide +kernel)).mp ok)
  · intro ok
    exact bad72 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words76) (k' := words72) (by decide +kernel)).mp ok)
  · intro ok
    exact bad73 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words76) (k' := words73) (by decide +kernel)).mp ok)
  · intro ok
    exact bad74 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words76) (k' := words74) (by decide +kernel)).mp ok)
  · intro ok
    exact bad75 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words76) (k' := words75) (by decide +kernel)).mp ok)


private def words77 : List Nat := [257,265,596,812,1232,1652,2256]

private theorem bad77 : ¬ CanBuild basis words77 11 := by
  apply impossible_by_pivot (w:=596) (options:=[20,68,80,516,528,576]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad45 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 20 :: words77) (k' := words45) (by decide +kernel)).mp ok)
  · intro ok
    exact bad52 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 68 :: words77) (k' := words52) (by decide +kernel)).mp ok)
  · intro ok
    exact bad58 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words77) (k' := words58) (by decide +kernel)).mp ok)
  · intro ok
    exact bad64 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 516 :: words77) (k' := words64) (by decide +kernel)).mp ok)
  · intro ok
    exact bad70 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 528 :: words77) (k' := words70) (by decide +kernel)).mp ok)
  · intro ok
    exact bad76 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 576 :: words77) (k' := words76) (by decide +kernel)).mp ok)


private def words78 : List Nat := [20,80,264,265,596,812,1232,1652,2256]

private theorem bad78 : ¬ CanBuild basis words78 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words79 : List Nat := [20,144,264,265,596,812,1232,1652,2256]

private theorem bad79 : ¬ CanBuild basis words79 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words80 : List Nat := [20,192,264,265,596,812,1232,1652,2256]

private theorem bad80 : ¬ CanBuild basis words80 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words81 : List Nat := [20,264,265,596,812,1040,1232,1652,2256]

private theorem bad81 : ¬ CanBuild basis words81 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words82 : List Nat := [20,264,265,596,812,1088,1232,1652,2256]

private theorem bad82 : ¬ CanBuild basis words82 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words83 : List Nat := [20,264,265,596,812,1152,1232,1652,2256]

private theorem bad83 : ¬ CanBuild basis words83 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words84 : List Nat := [20,264,265,596,812,1232,1652,2256]

private theorem bad84 : ¬ CanBuild basis words84 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad78 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words84) (k' := words78) (by decide +kernel)).mp ok)
  · intro ok
    exact bad79 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words84) (k' := words79) (by decide +kernel)).mp ok)
  · intro ok
    exact bad80 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words84) (k' := words80) (by decide +kernel)).mp ok)
  · intro ok
    exact bad81 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words84) (k' := words81) (by decide +kernel)).mp ok)
  · intro ok
    exact bad82 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words84) (k' := words82) (by decide +kernel)).mp ok)
  · intro ok
    exact bad83 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words84) (k' := words83) (by decide +kernel)).mp ok)


private def words85 : List Nat := [68,80,264,265,596,812,1232,1652,2256]

private theorem bad85 : ¬ CanBuild basis words85 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words86 : List Nat := [68,144,264,265,596,812,1232,1652,2256]

private theorem bad86 : ¬ CanBuild basis words86 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words87 : List Nat := [68,192,264,265,596,812,1232,1652,2256]

private theorem bad87 : ¬ CanBuild basis words87 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words88 : List Nat := [68,264,265,596,812,1040,1232,1652,2256]

private theorem bad88 : ¬ CanBuild basis words88 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words89 : List Nat := [68,264,265,596,812,1088,1232,1652,2256]

private theorem bad89 : ¬ CanBuild basis words89 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words90 : List Nat := [68,264,265,596,812,1152,1232,1652,2256]

private theorem bad90 : ¬ CanBuild basis words90 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words91 : List Nat := [68,264,265,596,812,1232,1652,2256]

private theorem bad91 : ¬ CanBuild basis words91 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad85 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words91) (k' := words85) (by decide +kernel)).mp ok)
  · intro ok
    exact bad86 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words91) (k' := words86) (by decide +kernel)).mp ok)
  · intro ok
    exact bad87 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words91) (k' := words87) (by decide +kernel)).mp ok)
  · intro ok
    exact bad88 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words91) (k' := words88) (by decide +kernel)).mp ok)
  · intro ok
    exact bad89 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words91) (k' := words89) (by decide +kernel)).mp ok)
  · intro ok
    exact bad90 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words91) (k' := words90) (by decide +kernel)).mp ok)


private def words92 : List Nat := [80,84,264,265,596,812,1232,1652,2256]

private theorem bad92 : ¬ CanBuild basis words92 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words93 : List Nat := [80,264,265,516,596,812,1232,1652,2256]

private theorem bad93 : ¬ CanBuild basis words93 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words94 : List Nat := [80,264,265,528,596,812,1232,1652,2256]

private theorem bad94 : ¬ CanBuild basis words94 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words95 : List Nat := [80,264,265,576,596,812,1232,1652,2256]

private theorem bad95 : ¬ CanBuild basis words95 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words96 : List Nat := [80,264,265,592,596,812,1232,1652,2256]

private theorem bad96 : ¬ CanBuild basis words96 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words97 : List Nat := [80,264,265,596,812,1232,1652,2256]

private theorem bad97 : ¬ CanBuild basis words97 11 := by
  apply impossible_by_pivot (w:=596) (options:=[20,68,84,516,528,576,592]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad78 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 20 :: words97) (k' := words78) (by decide +kernel)).mp ok)
  · intro ok
    exact bad85 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 68 :: words97) (k' := words85) (by decide +kernel)).mp ok)
  · intro ok
    exact bad92 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 84 :: words97) (k' := words92) (by decide +kernel)).mp ok)
  · intro ok
    exact bad93 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 516 :: words97) (k' := words93) (by decide +kernel)).mp ok)
  · intro ok
    exact bad94 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 528 :: words97) (k' := words94) (by decide +kernel)).mp ok)
  · intro ok
    exact bad95 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 576 :: words97) (k' := words95) (by decide +kernel)).mp ok)
  · intro ok
    exact bad96 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 592 :: words97) (k' := words96) (by decide +kernel)).mp ok)


private def words98 : List Nat := [144,264,265,516,596,812,1232,1652,2256]

private theorem bad98 : ¬ CanBuild basis words98 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words99 : List Nat := [192,264,265,516,596,812,1232,1652,2256]

private theorem bad99 : ¬ CanBuild basis words99 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words100 : List Nat := [264,265,516,596,812,1040,1232,1652,2256]

private theorem bad100 : ¬ CanBuild basis words100 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words101 : List Nat := [264,265,516,596,812,1088,1232,1652,2256]

private theorem bad101 : ¬ CanBuild basis words101 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words102 : List Nat := [264,265,516,596,812,1152,1232,1652,2256]

private theorem bad102 : ¬ CanBuild basis words102 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words103 : List Nat := [264,265,516,596,812,1232,1652,2256]

private theorem bad103 : ¬ CanBuild basis words103 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad93 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words103) (k' := words93) (by decide +kernel)).mp ok)
  · intro ok
    exact bad98 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words103) (k' := words98) (by decide +kernel)).mp ok)
  · intro ok
    exact bad99 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words103) (k' := words99) (by decide +kernel)).mp ok)
  · intro ok
    exact bad100 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words103) (k' := words100) (by decide +kernel)).mp ok)
  · intro ok
    exact bad101 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words103) (k' := words101) (by decide +kernel)).mp ok)
  · intro ok
    exact bad102 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words103) (k' := words102) (by decide +kernel)).mp ok)


private def words104 : List Nat := [144,264,265,528,596,812,1232,1652,2256]

private theorem bad104 : ¬ CanBuild basis words104 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words105 : List Nat := [192,264,265,528,596,812,1232,1652,2256]

private theorem bad105 : ¬ CanBuild basis words105 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words106 : List Nat := [264,265,528,596,812,1040,1232,1652,2256]

private theorem bad106 : ¬ CanBuild basis words106 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words107 : List Nat := [264,265,528,596,812,1088,1232,1652,2256]

private theorem bad107 : ¬ CanBuild basis words107 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words108 : List Nat := [264,265,528,596,812,1152,1232,1652,2256]

private theorem bad108 : ¬ CanBuild basis words108 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words109 : List Nat := [264,265,528,596,812,1232,1652,2256]

private theorem bad109 : ¬ CanBuild basis words109 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad94 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words109) (k' := words94) (by decide +kernel)).mp ok)
  · intro ok
    exact bad104 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words109) (k' := words104) (by decide +kernel)).mp ok)
  · intro ok
    exact bad105 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words109) (k' := words105) (by decide +kernel)).mp ok)
  · intro ok
    exact bad106 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words109) (k' := words106) (by decide +kernel)).mp ok)
  · intro ok
    exact bad107 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words109) (k' := words107) (by decide +kernel)).mp ok)
  · intro ok
    exact bad108 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words109) (k' := words108) (by decide +kernel)).mp ok)


private def words110 : List Nat := [144,264,265,576,596,812,1232,1652,2256]

private theorem bad110 : ¬ CanBuild basis words110 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words111 : List Nat := [192,264,265,576,596,812,1232,1652,2256]

private theorem bad111 : ¬ CanBuild basis words111 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words112 : List Nat := [264,265,576,596,812,1040,1232,1652,2256]

private theorem bad112 : ¬ CanBuild basis words112 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words113 : List Nat := [264,265,576,596,812,1088,1232,1652,2256]

private theorem bad113 : ¬ CanBuild basis words113 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words114 : List Nat := [264,265,576,596,812,1152,1232,1652,2256]

private theorem bad114 : ¬ CanBuild basis words114 11 := 
  rejection_sound (by decide +kernel) (rs := menus) (by decide +kernel)

private def words115 : List Nat := [264,265,576,596,812,1232,1652,2256]

private theorem bad115 : ¬ CanBuild basis words115 11 := by
  apply impossible_by_pivot (w:=1232) (options:=[80,144,192,1040,1088,1152]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad95 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words115) (k' := words95) (by decide +kernel)).mp ok)
  · intro ok
    exact bad110 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 144 :: words115) (k' := words110) (by decide +kernel)).mp ok)
  · intro ok
    exact bad111 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 192 :: words115) (k' := words111) (by decide +kernel)).mp ok)
  · intro ok
    exact bad112 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1040 :: words115) (k' := words112) (by decide +kernel)).mp ok)
  · intro ok
    exact bad113 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1088 :: words115) (k' := words113) (by decide +kernel)).mp ok)
  · intro ok
    exact bad114 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 1152 :: words115) (k' := words114) (by decide +kernel)).mp ok)


private def words116 : List Nat := [264,265,596,812,1232,1652,2256]

private theorem bad116 : ¬ CanBuild basis words116 11 := by
  apply impossible_by_pivot (w:=596) (options:=[20,68,80,516,528,576]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · intro ok
    exact bad84 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 20 :: words116) (k' := words84) (by decide +kernel)).mp ok)
  · intro ok
    exact bad91 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 68 :: words116) (k' := words91) (by decide +kernel)).mp ok)
  · intro ok
    exact bad97 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 80 :: words116) (k' := words97) (by decide +kernel)).mp ok)
  · intro ok
    exact bad103 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 516 :: words116) (k' := words103) (by decide +kernel)).mp ok)
  · intro ok
    exact bad109 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 528 :: words116) (k' := words109) (by decide +kernel)).mp ok)
  · intro ok
    exact bad115 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 576 :: words116) (k' := words115) (by decide +kernel)).mp ok)


private def words117 : List Nat := [265,596,812,1232,1652,2256]

private theorem bad117 : ¬ CanBuild basis words117 11 := by
  apply impossible_by_pivot (w:=265) (options:=[9,257,264]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · intro ok
    exact bad38 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 9 :: words117) (k' := words38) (by decide +kernel)).mp ok)
  · intro ok
    exact bad77 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 257 :: words117) (k' := words77) (by decide +kernel)).mp ok)
  · intro ok
    exact bad116 ((canBuild_congr (s := basis) (s' := basis) rfl (k := 264 :: words117) (k' := words116) (by decide +kernel)).mp ok)


theorem original : ¬ CanBuild (sources (projectFamily row192.1)) (requests (projectFamily row192.1)) (capacity (projectFamily row192.1)) := by
  rw [show capacity (projectFamily row192.1) = 11 by decide +kernel]
  intro yes
  apply bad117
  exact (canBuild_congr (s := sources (projectFamily row192.1)) (s' := basis) (k := requests (projectFamily row192.1)) (k' := words117) (by decide +kernel) (by decide +kernel)).mp yes

end Split192

theorem cost192 : costCheck (projectFamily row192.1) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact Split192.original ((full_budget_iff (List.nodup_dedup _)).mp yes)

#print axioms cost192

end MonotoneMatrix5577210073.SignalPrices

