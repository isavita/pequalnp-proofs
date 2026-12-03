import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15.Runtime

abbrev directT {α : Type} (n : ℕ) (f : ℕ → α) := f n
abbrev directB (n : ℕ) (f : ℕ → Bool) := f n

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      directT (Nat.land w.hi w.s1) (fun wA =>
      directT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (directB (Nat.lor r0 w.s0) (fun r1 =>
           directB (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)


theorem disjGo_correct (m : ℕ) (ws : List W) :
    disjPairGo m ws = PEqualNP.Outside.V_meta_124687__k15.disjPairGo m ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [disjPairGo, PEqualNP.Outside.V_meta_124687__k15.disjPairGo] at ih ⊢
    simp only [stT_eq, st_eq, directT, directB]

theorem disj_correct (m : ℕ) (ws : List W) : disjPair m ws = PEqualNP.Outside.V_meta_124687__k15.disjPair m ws := by
  simp only [disjPair, PEqualNP.Outside.V_meta_124687__k15.disjPair, disjGo_correct]

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if Nat.beq tt 0 || Nat.beq tt cell || Nat.beq tt a.tt || Nat.beq tt b.tt then [] else
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if memW tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0


private theorem keep_correct (m : ℕ) (p q : Bool) (s v : ℕ) (ws : List W) :
    keepChk m p q s v ws = PEqualNP.Outside.V_meta_124687__k15.keepChk m p q s v ws := by
  simp only [keepChk, PEqualNP.Outside.V_meta_124687__k15.keepChk, disj_correct]

private theorem oneB_correct : @kidsBOne = @PEqualNP.Outside.V_meta_124687__k15.kidsBOne := by
  funext cell m guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr
  simp only [kidsBOne, PEqualNP.Outside.V_meta_124687__k15.kidsBOne, keep_correct]

private theorem inner_correct (cell m guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a : W) (sa : ℕ) (pre rest mid : List W) (pc : ℕ) :
    kidsBInner cell m guard d maxNext sz ls pz ws a sa pre rest mid pc =
      PEqualNP.Outside.V_meta_124687__k15.kidsBInner cell m guard d maxNext sz ls pz ws a sa pre rest mid pc := by
  induction rest generalizing mid pc with
  | nil => rfl
  | cons b rest ih => simp only [kidsBInner, PEqualNP.Outside.V_meta_124687__k15.kidsBInner, oneB_correct, ih]

private theorem outer_correct (cell m guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ)
    (ws rest pre : List W) (pc : ℕ) :
    kidsBOuter cell m guard d maxNext sz ls pz ws rest pre pc =
      PEqualNP.Outside.V_meta_124687__k15.kidsBOuter cell m guard d maxNext sz ls pz ws rest pre pc := by
  induction rest generalizing pre pc with
  | nil => rfl
  | cons a rest ih => simp only [kidsBOuter, PEqualNP.Outside.V_meta_124687__k15.kidsBOuter, inner_correct, ih]

private theorem oneU_correct : @kidsUOne = @PEqualNP.Outside.V_meta_124687__k15.kidsUOne := by
  funext cell m guard d maxNext sz ls pz ws a preCut r post
  simp only [kidsUOne, PEqualNP.Outside.V_meta_124687__k15.kidsUOne, keep_correct]

private theorem unary_correct (cell m guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ)
    (ws rest pre : List W) (pc : ℕ) :
    kidsU cell m guard d maxNext sz ls pz ws rest pre pc =
      PEqualNP.Outside.V_meta_124687__k15.kidsU cell m guard d maxNext sz ls pz ws rest pre pc := by
  induction rest generalizing pre pc with
  | nil => rfl
  | cons a rest ih => simp only [kidsU, PEqualNP.Outside.V_meta_124687__k15.kidsU, oneU_correct, ih]

theorem children_correct (cell m guard k : ℕ) (state : St) :
    kidsLB cell m guard k state = PEqualNP.Outside.V_meta_124687__k15.kidsLB cell m guard k state ∧
    kidsLU cell m guard k state = PEqualNP.Outside.V_meta_124687__k15.kidsLU cell m guard k state := by
  simp only [kidsLB, PEqualNP.Outside.V_meta_124687__k15.kidsLB, kidsLU, PEqualNP.Outside.V_meta_124687__k15.kidsLU, outer_correct, unary_correct, and_self]

end PEqualNP.Outside.V_meta_124687__k15.Runtime
#print axioms PEqualNP.Outside.V_meta_124687__k15.Runtime.children_correct
