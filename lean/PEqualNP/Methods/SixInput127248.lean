import PEqualNP.Outside.V_meta_127519__k12

/-!
# Bounds for the six-input truth table 4596679377998753786

The proof transfers lower bounds from restrictions of the truth table after rebuilding
the live wires on each restriction. The underlying circuit normalization and the
alternating-chain bound are imported from the desk's checked six-input synthesis proof.
-/

namespace PEqualNP.Methods.SixInput127248

open PEqualNP.Outside.V_meta_127519__k12

namespace TableRestriction


abbrev GateList := List (Nat × Nat × Nat)
abbrev Position := List Nat × Nat × Nat × Nat × Nat

def excluded (Z tab budget : Nat) : Position → Prop
  | (state,o,a,b,d) => ∀ path, path.length ≤ budget →
      PORSteps true Z (normZ true Z tab) o a b d state path → False

def nextPositions (Z mask : Nat) (pts : List Nat) (budget : Nat) : Position → List Position
  | (state,o,la,lb,ld) =>
    state.flatMap fun a => state.flatMap fun b => (List.range 4).flatMap fun d =>
      kpList.filterMap fun k =>
        let c := stepVal true Z d a b
        let nxt := applyStep state a b c k.1 k.2
        if a < b ∧ !trivW true Z c = true ∧ c ∉ state ∧
          (o = 0 ∨ a = o ∨ b = o ∨ la < a ∨ (la = a ∧ (lb < b ∨ (lb = b ∧ ld < d)))) ∧
          nxt.length - 1 ≤ budget ∧ validOK true Z mask nxt pts = true then
          some (nxt,c,a,b,d)
        else none

lemma split_position {Z tab mask budget : Nat} {flip : Bool} {pts : List Nat}
    {state : List Nat} {o la lb ld : Nat} (hZ : Z ≤ full64)
    (hMask : ptsMaskOK true flip Z tab mask pts = true) (hEmpty : state ≠ [normZ true Z tab])
    (children : ∀ p ∈ nextPositions Z mask pts budget (state,o,la,lb,ld), excluded Z tab budget p) :
    excluded Z tab (budget + 1) (state,o,la,lb,ld) := by
  intro path hlen hp
  cases path with
  | nil => exact hEmpty hp
  | cons gate rest =>
    rcases gate with ⟨a,b,d,ka,kb⟩
    rcases hp with ⟨_,ha,hb,hab,hd,hnt,hnew,hprev,hr⟩
    let c := stepVal true Z d a b
    let nxt := applyStep state a b c ka kb
    have hrlen : rest.length ≤ budget := by simpa using hlen
    have hnum : nxt.length - 1 ≤ budget := (porSteps_len_bound hr).trans hrlen
    have hv : validOK true Z mask nxt pts = true := Bool.eq_true_of_not_eq_false (fun hu =>
      validOK_false_no_por hZ hMask (fun _ hw => hw) hu hr)
    have hk : (ka,kb) ∈ kpList := by cases ka <;> cases kb <;> decide
    have hmem : (nxt,c,a,b,d) ∈ nextPositions Z mask pts budget (state,o,la,lb,ld) := by
      simp only [nextPositions, List.mem_flatMap]
      refine ⟨a,ha,b,hb,d,List.mem_range.mpr hd,?_⟩
      apply List.mem_filterMap.mpr
      refine ⟨(ka,kb),hk,?_⟩
      exact ite_eq_left ⟨hab,hnt,hnew,hprev,hnum,hv⟩
    exact children _ hmem rest hrlen hr

def prefixPool (Z : Nat) (pool : List Nat) : GateList → List Nat
  | [] => pool
  | (a,b,d)::ds => prefixPool Z (stepVal true Z d a b :: pool) ds

def prefixOK (Z : Nat) (pool : List Nat) : GateList → Bool
  | [] => true
  | (a,b,d)::ds => pool.contains a && pool.contains b && decide (d < 4) &&
      prefixOK Z (stepVal true Z d a b :: pool) ds

lemma usePrefix (Z : Nat) (head : GateList) (pool : List Nat) (tail : GateList) (target : Nat)
    (h : prefixOK Z pool head = true)
    (hv : ValidProg true Z (prefixPool Z pool head) tail target) :
    ValidProg true Z pool (head ++ tail) target := by
  induction head generalizing pool with
  | nil => exact hv
  | cons g gs ih =>
    rcases g with ⟨a,b,d⟩
    simp only [prefixOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,ih _ h.2 hv⟩

def bankLower (Z tab : Nat) (pool : List Nat) (l : Nat) : Prop :=
  ∀ p, ValidProg true Z pool p (normZ true Z tab) → l ≤ p.length

lemma lift_restriction {Z tab small lower budget o a b d : Nat}
    {state pool : List Nat} {setup : GateList}
    (hz : Z ≤ full64) (hr : small ≤ full64) (hs : small &&& Z = small)
    (hnt : !trivW true small tab = true) (hbound : bankLower small tab pool lower)
    (hsetup : prefixOK small pool setup = true)
    (hcover : state.all (fun w => trivW true small w ||
      (prefixPool small pool setup).contains (normZ true small w)) = true)
    (hcost : budget + setup.length < lower + zCount state small) :
    excluded Z tab budget (state,o,a,b,d) := by
  intro path hlen hpor
  have ht : !trivW true small (normZ true Z tab) = true := by
    rw [← normZ_trivW true hr, normZ_idem true hr hs, normZ_trivW true hr]
    exact hnt
  have hsupply (w) (hw : w ∈ state) (hn : !trivW true small w = true) :
      normZ true small w ∈ prefixPool small pool setup := by
    have h := List.all_eq_true.mp hcover w hw
    have ht0 : trivW true small w = false := by cases eqn : trivW true small w <;> simp_all
    simpa [ht0] using h
  obtain ⟨p,hp,hv⟩ := validProg_proj_from_por hr hz hs hsupply hpor ht
  rw [normZ_idem true hr hs] at hv
  have requirement := hbound _ (usePrefix small setup pool p _ hsetup hv)
  have consumed := zCount_le_trivSteps hr hs ht hpor
  have counted := count_split_steps true Z small state path
  simp only [List.length_append] at requirement
  omega

lemma root_lower (tab mask budget : Nat) (pts state : List Nat) (flip : Bool)
    (hbase : baseOK true flip full64 tab mask pts [] [] = true)
    (hcollect : (chkSubsCollect true full64 (normZ true full64 tab) mask pts [] [] budget
      (varsSorted true full64) [] [(state,[],[],budget,0,0,0,0)]).isSome = true)
    (hroot : excluded full64 tab budget (state,0,0,0,0)) : LowU true full64 tab (budget + 1) := by
  apply prove_lowU_jobs true flip full64 tab mask pts [] [] budget _ hbase True.intro hcollect
  intro j hj
  simp only [List.mem_singleton] at hj
  subst j
  exact fun path hlen hp _ => hroot path hlen hp

end TableRestriction

namespace TableRestriction


inductive Certificate where
  | cut (index : Nat) (setup : List Nat)
  | split (children : List Certificate)

def decodeSetup (Z : Nat) : List Nat → List Nat → GateList
  | _, [] => []
  | pool, code::codes =>
    let a := pool.getD (code % 32) 0
    let b := pool.getD (code / 32 % 32) 0
    let d := code / 1024
    (a,b,d)::decodeSetup Z (stepVal true Z d a b :: pool) codes

def cutOK (Z tab budget : Nat) (records : List (Nat × Nat)) (p : Position)
    (index : Nat) (codes : List Nat) : Bool :=
  match records[index]? with
  | none => false
  | some (small, l) =>
    let raw := varsOf true small
    let setup := decodeSetup small raw codes
    decide (small ≤ full64) && (small &&& Z == small) && !trivW true small tab &&
      prefixOK small raw setup &&
      p.1.all (fun w => trivW true small w ||
        (prefixPool small raw setup).contains (normZ true small w)) &&
      decide (budget + setup.length < l + zCount p.1 small)

lemma cut_sound {Z tab budget : Nat} {records : List (Nat × Nat)} (hZ : Z ≤ full64)
    (available : ∀ r ∈ records, LowU true r.1 tab r.2) (p : Position) (i : Nat) (codes : List Nat)
    (h : cutOK Z tab budget records p i codes = true) : excluded Z tab budget p := by
  rcases p with ⟨state,o,a,b,d⟩
  unfold cutOK at h
  cases hi : records[i]? with
  | none => simp [hi] at h
  | some r =>
    rcases r with ⟨small,l⟩
    rw [hi] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have member := List.mem_of_getElem? hi
    exact lift_restriction hZ h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2
      (available _ member) h.1.1.2 h.1.2 h.2

def pairCheck {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => f x y && pairCheck f xs ys
  | _,_ => false

lemma checked_member {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β}
    (h : pairCheck f xs ys = true) {x : α} (hx : x ∈ xs) : ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons v vs ih =>
    cases ys with
    | nil => simp [pairCheck] at h
    | cons w ws =>
      simp only [pairCheck, Bool.and_eq_true] at h
      have hl := h
      rcases List.mem_cons.mp hx with eq | mem
      · subst v; exact ⟨w, hl.1⟩
      · exact ih hl.2 mem

def checkTree (Z tab mask : Nat) (pts : List Nat) (records : List (Nat × Nat)) :
    Nat → Position → Certificate → Bool
  | k, p, .cut i codes => cutOK Z tab k records p i codes
  | 0, p, .split _ => p.1 != [normZ true Z tab]
  | k+1, p, .split branches =>
    p.1 != [normZ true Z tab] &&
      pairCheck (checkTree Z tab mask pts records k) (nextPositions Z mask pts k p) branches

lemma checkTree_sound {Z tab mask : Nat} {flip : Bool} {pts : List Nat}
    {records : List (Nat × Nat)} (hZ : Z ≤ full64)
    (hm : ptsMaskOK true flip Z tab mask pts = true)
    (available : ∀ r ∈ records, LowU true r.1 tab r.2) (k : Nat) (p : Position) (cert : Certificate)
    (h : checkTree Z tab mask pts records k p cert = true) : excluded Z tab k p := by
  induction k generalizing p cert with
  | zero =>
    cases cert with
    | cut i codes => exact cut_sound hZ available p i codes h
    | split branches =>
      rcases p with ⟨state,o,a,b,d⟩
      have hn : state ≠ [normZ true Z tab] := by simpa [checkTree] using h
      intro path hnlen hp
      have he : path = [] := List.length_eq_zero_iff.mp (by omega)
      subst path; exact hn hp
  | succ k ih =>
    cases cert with
    | cut i codes => exact cut_sound hZ available p i codes h
    | split branches =>
      rcases p with ⟨state,o,a,b,d⟩
      simp only [checkTree, Bool.and_eq_true] at h
      have hs := h
      apply split_position hZ hm (by simpa using hs.1)
      intro q hq
      obtain ⟨tree,htree⟩ := checked_member hs.2 hq
      exact ih q tree htree

def initialJobs (k : Nat) (states : List (List Nat)) :
    List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat) :=
  states.map (fun s => (s,[],[],k,0,0,0,0))

lemma certifiedFloor (Z tab mask k : Nat) (flip : Bool) (pts : List Nat) (states : List (List Nat))
    (records : List (Nat × Nat)) (trees : List Certificate)
    (hZ : Z ≤ full64)
    (hbase : baseOK true flip Z tab mask pts [] [] = true)
    (hm : ptsMaskOK true flip Z tab mask pts = true)
    (hs : (chkSubsCollect true Z (normZ true Z tab) mask pts [] [] k (varsSorted true Z) []
      (initialJobs k states)).isSome = true)
    (available : ∀ r ∈ records, LowU true r.1 tab r.2)
    (ht : pairCheck (fun s tree => checkTree Z tab mask pts records k (s,0,0,0,0) tree)
      states trees = true) : LowU true Z tab (k+1) := by
  apply prove_lowU_jobs true flip Z tab mask pts [] [] k _ hbase True.intro hs
  intro j hj
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hj
  obtain ⟨tree,h⟩ := checked_member ht mem
  have noPath := checkTree_sound hZ hm available k (s,0,0,0,0) tree h
  exact fun path hlen hp _ => noPath path hlen hp

end TableRestriction

namespace TableRestriction


def verifiedNodes (Z tab k : Nat) : List Position → Prop
  | [] => True
  | p::ps => excluded Z tab k p ∧ verifiedNodes Z tab k ps

lemma verified_at {Z tab k : Nat} {ps : List Position} (v : verifiedNodes Z tab k ps)
    {p : Position} (h : p ∈ ps) : excluded Z tab k p := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst p; exact v.1
    · exact ih v.2 mem

lemma join_named {Z tab k mask : Nat} {flip : Bool} {pts : List Nat} {p : Position} {ps : List Position}
    (hz : Z ≤ full64) (hm : ptsMaskOK true flip Z tab mask pts = true)
    (hn : p.1 ≠ [normZ true Z tab]) (hs : nextPositions Z mask pts k p = ps)
    (hv : verifiedNodes Z tab k ps) : excluded Z tab (k+1) p := by
  rcases p with ⟨s,o,a,b,d⟩
  apply split_position hz hm hn
  intro q hq
  exact verified_at hv (hs ▸ hq)

lemma verified_by_tree {Z tab k mask : Nat} {flip : Bool} {pts : List Nat}
    {records : List (Nat × Nat)} (hz : Z ≤ full64) (hm : ptsMaskOK true flip Z tab mask pts = true)
    (available : ∀ r ∈ records, LowU true r.1 tab r.2) (ps : List Position) (trees : List Certificate)
    (h : pairCheck (checkTree Z tab mask pts records k) ps trees = true) :
    verifiedNodes Z tab k ps := by
  induction ps generalizing trees with
  | nil => trivial
  | cons p ps ih =>
    cases trees with
    | nil => simp [pairCheck] at h
    | cons t ts =>
      simp only [pairCheck,Bool.and_eq_true] at h
      exact ⟨checkTree_sound hz hm available _ _ _ h.1, ih _ h.2⟩

lemma verified_append {Z tab k} {ps qs : List Position} (h : verifiedNodes Z tab k ps)
    (h' : verifiedNodes Z tab k qs) : verifiedNodes Z tab k (ps ++ qs) := by
  induction ps with
  | nil => exact h'
  | cons p ps ih => exact ⟨h.1,ih h.2⟩

end TableRestriction

namespace SixInputBounds
open TableRestriction

def target : Nat := 4596679377998753786

def points (mask : Nat) : List Nat :=
  (List.range 64).filter (fun p => mask.testBit p)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a0000000000000_3 : LowU true 0xa0a0000000000000 target 3 :=
  prove_lowU true false 0xa0a0000000000000 target 0x8020000000000000 (points 0x2080000000000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_4444000000000000_3 : LowU true 0x4444000000000000 target 3 :=
  prove_lowU true false 0x4444000000000000 target 0x4004000000000000 (points 0x440000000000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_fcfc000000000000_6 : LowU true 0xfcfc000000000000 target 6 :=
  prove_lowU true true 0xfcfc000000000000 target 0x3cc8000000000000 (points 0xc034000000000000)
    [0xa0a0000000000000, 0x4444000000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050000000000000_3 : LowU true 0x5050000000000000 target 3 :=
  prove_lowU true false 0x5050000000000000 target 0x4010000000000000 (points 0x1040000000000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f000f00000000000_3 : LowU true 0xf000f00000000000 target 3 :=
  prove_lowU true false 0xf000f00000000000 target 0xc000500000000000 (points 0x3000a00000000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f050f05000000000_6 : LowU true 0xf050f05000000000 target 6 :=
  prove_lowU true false 0xf050f05000000000 target 0xc010505000000000 (points 0x3040a00000000000)
    [0x5050000000000000, 0xf000f00000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_f000f00000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c000000000_3 : LowU true 0xc0c0c0c000000000 target 3 :=
  prove_lowU true false 0xc0c0c0c000000000 target 0xc000404000000000 (points 0xc0808000000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ccccc0c000000000_6 : LowU true 0xccccc0c000000000 target 6 :=
  prove_lowU true true 0xccccc0c000000000 target 0xcc8808000000000 (points 0xc004404000000000)
    [0x4444000000000000, 0xc0c0c0c000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_fcfcfcfc00000000_8 : LowU true 0xfcfcfcfc00000000 target 8 :=
  prove_lowU true true 0xfcfcfcfc00000000 target 0x3cc8ac8800000000 (points 0xc034507400000000)
    [0xfcfc000000000000, 0xf050f05000000000, 0xccccc0c000000000] [6, 6, 6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fcfc000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f050f05000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_ccccc0c000000000_6⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_eeee000000000000_6 : LowU true 0xeeee000000000000 target 6 :=
  prove_lowU true true 0xeeee000000000000 target 0x2eca000000000000 (points 0xc024000000000000)
    [0xa0a0000000000000, 0x4444000000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1111_3 : LowU true 0x1111 target 3 :=
  prove_lowU true false 0x1111 target 0x1001 (points 0x110)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_44440000_3 : LowU true 0x44440000 target 3 :=
  prove_lowU true false 0x44440000 target 0x40040000 (points 0x4400000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050000055550000_6 : LowU true 0x5050000055550000 target 6 :=
  prove_lowU true true 0x5050000055550000 target 0x1040000015500000 (points 0x4010000040050000)
    [0x5050000000000000, 0x44440000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_4444_3 : LowU true 0x4444 target 3 :=
  prove_lowU true false 0x4444 target 0x4004 (points 0x440)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_11111111_4 : LowU true 0x11111111 target 4 :=
  prove_lowU true true 0x11111111 target 0x11100110 (points 0x11001)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f000f000_3 : LowU true 0xf000f000 target 3 :=
  prove_lowU true false 0xf000f000 target 0xc0005000 (points 0x3000a000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f5f5f5f5_7 : LowU true 0xf5f5f5f5 target 7 :=
  prove_lowU true true 0xf5f5f5f5 target 0x35f0a5f0 (points 0xc0055005)
    [0x4444, 0x44440000, 0x11111111, 0xf000f000] [3, 3, 4, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, ⟨⟨by decide, by decide, by decide, f_11111111_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f000_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_333300000000_4 : LowU true 0x333300000000 target 4 :=
  prove_lowU true false 0x333300000000 target 0x103100000000 (points 0x230200000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_333300001111_6 : LowU true 0x333300001111 target 6 :=
  prove_lowU true false 0x333300001111 target 0x103100001001 (points 0x230200000110)
    [0x1111, 0x333300000000] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ff000000000000_3 : LowU true 0xff000000000000 target 3 :=
  prove_lowU true false 0xff000000000000 target 0x35000000000000 (points 0xca000000000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0ff000000000000_6 : LowU true 0xf0ff000000000000 target 6 :=
  prove_lowU true false 0xf0ff000000000000 target 0xc035000000000000 (points 0x30ca000000000000)
    [0x5050000000000000, 0xa0a0000000000000, 0xff000000000000] [3, 3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ff0fff0f_6 : LowU true 0xff0fff0f target 6 :=
  prove_lowU true true 0xff0fff0f target 0x3f0aaf0a (points 0xc0055005)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3300000033_3 : LowU true 0x3300000033 target 3 :=
  prove_lowU true false 0x3300000033 target 0x3100000001 (points 0x200000032)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_330000000033_4 : LowU true 0x330000000033 target 4 :=
  prove_lowU true true 0x330000000033 target 0x230000000032 (points 0x100000000001)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_333300000033_6 : LowU true 0x333300000033 target 6 :=
  prove_lowU true true 0x333300000033 target 0x230200000032 (points 0x103100000001)
    [0x333300000000, 0x3300000033, 0x330000000033] [4, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3300000033_3⟩, ⟨⟨by decide, by decide, by decide, f_330000000033_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f0f00000000000_6 : LowU true 0xf0f0f00000000000 target 6 :=
  prove_lowU true false 0xf0f0f00000000000 target 0xc030500000000000 (points 0x30c0a00000000000)
    [0x5050000000000000, 0xa0a0000000000000, 0xf000f00000000000] [3, 3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_f000f00000000000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_aaff000000000000_6 : LowU true 0xaaff000000000000 target 6 :=
  prove_lowU true true 0xaaff000000000000 target 0x2aca000000000000 (points 0x8035000000000000)
    [0xa0a0000000000000, 0xff000000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cccc0000000000_4 : LowU true 0xcccc0000000000 target 4 :=
  prove_lowU true true 0xcccc0000000000 target 0xc88c0000000000 (points 0x4400000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cccccc0000000000_6 : LowU true 0xcccccc0000000000 target 6 :=
  prove_lowU true true 0xcccccc0000000000 target 0xcc88c0000000000 (points 0xc004400000000000)
    [0x4444000000000000, 0xcccc0000000000] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_cccc0000000000_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ffffff0000000000_8 : LowU true 0xffffff0000000000 target 8 :=
  prove_lowU true true 0xffffff0000000000 target 0x3fcaaf0000000000 (points 0xc035500000000000)
    [0xf0f0f00000000000, 0xaaff000000000000, 0xcccccc0000000000, 0x5050000000000000] [6, 6, 6, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0f0f00000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_aaff000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_cccccc0000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3333_4 : LowU true 0x3333 target 4 :=
  prove_lowU true true 0x3333 target 0x2332 (points 0x1001)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ff00ffff_7 : LowU true 0xff00ffff target 7 :=
  prove_lowU true true 0xff00ffff target 0x3f00affa (points 0xc0005005)
    [0x4444, 0x3333, 0xf000f000] [3, 4, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_3333_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f0ffff_7 : LowU true 0xf0f0ffff target 7 :=
  prove_lowU true true 0xf0f0ffff target 0x30f0affa (points 0xc0005005)
    [0x4444, 0x3333, 0xf000f000] [3, 4, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_3333_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55000055000000_4 : LowU true 0x55000055000000 target 4 :=
  prove_lowU true false 0x55000055000000 target 0x15000040000000 (points 0x40000015000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55000055550000_6 : LowU true 0x55000055550000 target 6 :=
  prove_lowU true false 0x55000055550000 target 0x15000040050000 (points 0x40000015500000)
    [0x44440000, 0x55000055000000] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, ⟨⟨by decide, by decide, by decide, f_55000055000000_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_50005050505050_5 : LowU true 0x50005050505050 target 5 :=
  prove_lowU true false 0x50005050505050 target 0x10005040005000 (points 0x40000010500050)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_44004444004400_4 : LowU true 0x44004444004400 target 4 :=
  prove_lowU true false 0x44004444004400 target 0x4004440004000 (points 0x40000004000400)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_50005050005000_4 : LowU true 0x50005050005000 target 4 :=
  prove_lowU true false 0x50005050005000 target 0x10005040005000 (points 0x40000010000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55005555005500_6 : LowU true 0x55005555005500 target 6 :=
  prove_lowU true false 0x55005555005500 target 0x15005540005000 (points 0x40000015000500)
    [0x44004444004400, 0x50005050005000, 0x55000055000000] [4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44004444004400_4⟩, ⟨⟨by decide, by decide, by decide, f_50005050005000_4⟩, ⟨⟨by decide, by decide, by decide, f_55000055000000_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_50505555_5 : LowU true 0x50505555 target 5 :=
  prove_lowU true true 0x50505555 target 0x10500550 (points 0x40005005)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55445544_5 : LowU true 0x55445544 target 5 :=
  prove_lowU true true 0x55445544 target 0x15400540 (points 0x40045004)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55115511_5 : LowU true 0x55115511 target 5 :=
  prove_lowU true true 0x55115511 target 0x15100510 (points 0x40015001)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55005555555555_8 : LowU true 0x55005555555555 target 8 :=
  prove_lowU true false 0x55005555555555 target 0x15005540055005 (points 0x40000015500550)
    [0x55000055550000, 0x1111, 0x4444, 0x11111111, 0x50005050505050, 0x55005555005500, 0x50505555, 0x55445544, 0x55115511] [6, 3, 3, 4, 5, 6, 5, 5, 5] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_55000055550000_6⟩, ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_11111111_4⟩, ⟨⟨by decide, by decide, by decide, f_50005050505050_5⟩, ⟨⟨by decide, by decide, by decide, f_55005555005500_6⟩, ⟨⟨by decide, by decide, by decide, f_50505555_5⟩, ⟨⟨by decide, by decide, by decide, f_55445544_5⟩, ⟨⟨by decide, by decide, by decide, f_55115511_5⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f0c0c000000000_6 : LowU true 0xf0f0c0c000000000 target 6 :=
  prove_lowU true false 0xf0f0c0c000000000 target 0xc030404000000000 (points 0x30c0808000000000)
    [0x5050000000000000, 0xa0a0000000000000, 0xc0c0c0c000000000] [3, 3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc0ccc0c_4 : LowU true 0xcc0ccc0c target 4 :=
  prove_lowU true true 0xcc0ccc0c target 0xc088c08 (points 0xc0044004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_d000d000d000d000_3 : LowU true 0xd000d000d000d000 target 3 :=
  prove_lowU true false 0xd000d000d000d000 target 0xc0005000c0005000 (points 0x1000800010008000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_b000b000b000b000_3 : LowU true 0xb000b000b000b000 target 3 :=
  prove_lowU true true 0xb000b000b000b000 target 0x3000a0003000a000 (points 0x8000100080001000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ff33ff3300000000_7 : LowU true 0xff33ff3300000000 target 7 :=
  prove_lowU true true 0xff33ff3300000000 target 0x3f02af0200000000 (points 0xc031503100000000)
    [0x333300000000, 0xf000f00000000000] [4, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f00000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_afaf000000000000_6 : LowU true 0xafaf000000000000 target 6 :=
  prove_lowU true true 0xafaf000000000000 target 0x2f8a000000000000 (points 0x8025000000000000)
    [0xa0a0000000000000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, True.intro⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5454545400000000_6 : LowU true 0x5454545400000000 target 6 :=
  prove_lowU true false 0x5454545400000000 target 0x4014505400000000 (points 0x1440040000000000)
    [0x5050000000000000, 0x4444000000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_9090909000000000_4 : LowU true 0x9090909000000000 target 4 :=
  prove_lowU true false 0x9090909000000000 target 0x8010101000000000 (points 0x1080808000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_b0b0b0b000000000_6 : LowU true 0xb0b0b0b000000000 target 6 :=
  prove_lowU true false 0xb0b0b0b000000000 target 0x8030103000000000 (points 0x3080a08000000000)
    [0xa0a0000000000000, 0x9090909000000000] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_9090909000000000_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f0ffff00000000_8 : LowU true 0xf0f0ffff00000000 target 8 :=
  prove_lowU true true 0xf0f0ffff00000000 target 0x30c0af8a00000000 (points 0xc030507500000000)
    [0xb0b0b0b000000000, 0x5050000000000000, 0xa0a0000000000000, 0x333300000000] [6, 3, 3, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_b0b0b0b000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0a0f0a000000000_6 : LowU true 0xf0a0f0a000000000 target 6 :=
  prove_lowU true false 0xf0a0f0a000000000 target 0xc020502000000000 (points 0x3080a08000000000)
    [0xa0a0000000000000, 0xf000f00000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_f000f00000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_fffff0f000000000_8 : LowU true 0xfffff0f000000000 target 8 :=
  prove_lowU true true 0xfffff0f000000000 target 0x3fcaa08000000000 (points 0xc035507000000000)
    [0xaaff000000000000, 0xccccc0c000000000, 0xf0a0f0a000000000] [6, 6, 6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aaff000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_ccccc0c000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0a0f0a000000000_6⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_aaaa000000000000_4 : LowU true 0xaaaa000000000000 target 4 :=
  prove_lowU true true 0xaaaa000000000000 target 0x2a8a000000000000 (points 0x8020000000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a0a0a000000000_4 : LowU true 0xa0a0a0a000000000 target 4 :=
  prove_lowU true true 0xa0a0a0a000000000 target 0x2080a08000000000 (points 0x8020002000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_d0d0d0d000000000_6 : LowU true 0xd0d0d0d000000000 target 6 :=
  prove_lowU true false 0xd0d0d0d000000000 target 0xc010505000000000 (points 0x10c0808000000000)
    [0x5050000000000000, 0xc0c0c0c000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_e0e0e0e000000000_6 : LowU true 0xe0e0e0e000000000 target 6 :=
  prove_lowU true false 0xe0e0e0e000000000 target 0xc020406000000000 (points 0x20c0a08000000000)
    [0xa0a0000000000000, 0xc0c0c0c000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a050a05000000000_4 : LowU true 0xa050a05000000000 target 4 :=
  prove_lowU true false 0xa050a05000000000 target 0x8010005000000000 (points 0x2040a00000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0f0a0f000000000_6 : LowU true 0xa0f0a0f000000000 target 6 :=
  prove_lowU true false 0xa0f0a0f000000000 target 0x8030007000000000 (points 0x20c0a08000000000)
    [0xa0a0000000000000, 0xa050a05000000000] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a050a05000000000_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a0f0f000000000_5 : LowU true 0xa0a0f0f000000000 target 5 :=
  prove_lowU true false 0xa0a0f0f000000000 target 0x8020507000000000 (points 0x2080a08000000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5055505500000000_5 : LowU true 0x5055505500000000 target 5 :=
  prove_lowU true false 0x5055505500000000 target 0x4015505500000000 (points 0x1040000000000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0fff0ff00000000_8 : LowU true 0xf0fff0ff00000000 target 8 :=
  prove_lowU true false 0xf0fff0ff00000000 target 0xc035507500000000 (points 0x30caa08a00000000)
    [0xd0d0d0d000000000, 0xf0f0f00000000000, 0xf0f0c0c000000000, 0xf0ff000000000000, 0xf0a0f0a000000000, 0xe0e0e0e000000000, 0xa0f0a0f000000000, 0xa0a0f0f000000000, 0x5055505500000000, 0xff000000000000] [6, 6, 6, 6, 6, 6, 6, 5, 5, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_d0d0d0d000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0f0f00000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0f0c0c000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0ff000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0a0f0a000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_e0e0e0e000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_a0f0a0f000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_a0a0f0f000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_5055505500000000_5⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3300003300_4 : LowU true 0x3300003300 target 4 :=
  prove_lowU true false 0x3300003300 target 0x3100001000 (points 0x200002300)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5500ff005500ff_6 : LowU true 0x5500ff005500ff target 6 :=
  prove_lowU true false 0x5500ff005500ff target 0x15007500050005 (points 0x40008a005000fa)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc0ccc0c00000000_4 : LowU true 0xcc0ccc0c00000000 target 4 :=
  prove_lowU true true 0xcc0ccc0c00000000 target 0xc088c0800000000 (points 0xc004400400000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f3f3f3f300000000_8 : LowU true 0xf3f3f3f300000000 target 8 :=
  prove_lowU true true 0xf3f3f3f300000000 target 0x33c2a38200000000 (points 0xc031507100000000)
    [0xf050f05000000000, 0x5050000000000000, 0xa0a0000000000000, 0x333300000000] [6, 3, 3, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f050f05000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3300003333_6 : LowU true 0x3300003333 target 6 :=
  prove_lowU true true 0x3300003333 target 0x200002332 (points 0x3100001001)
    [0x1111, 0x3300000033, 0x3300003300] [3, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_3300000033_3⟩, ⟨⟨by decide, by decide, by decide, f_3300003300_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cccc00_4 : LowU true 0xcccc00 target 4 :=
  prove_lowU true true 0xcccc00 target 0xc88c00 (points 0x44000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cccccc00_6 : LowU true 0xcccccc00 target 6 :=
  prove_lowU true true 0xcccccc00 target 0xcc88c00 (points 0xc0044000)
    [0x44440000, 0xcccc00] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, ⟨⟨by decide, by decide, by decide, f_cccc00_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0cc0c0_4 : LowU true 0xc0cc0c0 target 4 :=
  prove_lowU true true 0xc0cc0c0 target 0xc0880c0 (points 0x44000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ccccc0c0_6 : LowU true 0xccccc0c0 target 6 :=
  prove_lowU true true 0xccccc0c0 target 0xcc880c0 (points 0xc0044000)
    [0x44440000, 0xc0cc0c0] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0cc0c0_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f0f000_4 : LowU true 0xf0f0f000 target 4 :=
  prove_lowU true true 0xf0f0f000 target 0x30f0a000 (points 0xc0005000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f00000f0f0_4 : LowU true 0xf00000f0f0 target 4 :=
  prove_lowU true true 0xf00000f0f0 target 0x800000a0f0 (points 0x7000005000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a000a0a0a0a0a0_4 : LowU true 0xa000a0a0a0a0a0 target 4 :=
  prove_lowU true true 0xa000a0a0a0a0a0 target 0x80008020a0a0a0 (points 0x20002080000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c000c0c0c0c0c0_4 : LowU true 0xc000c0c0c0c0c0 target 4 :=
  prove_lowU true true 0xc000c0c0c0c0c0 target 0xc0008000c080c0 (points 0x40c0004000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f000f0f0f0f0f0_7 : LowU true 0xf000f0f0f0f0f0 target 7 :=
  prove_lowU true true 0xf000f0f0f0f0f0 target 0xc0008030f0a0f0 (points 0x300070c0005000)
    [0xf0f0f000, 0xf00000f0f0, 0xa000a0a0a0a0a0, 0xc000c0c0c0c0c0, 0x50005050005000] [4, 4, 4, 4, 4] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0f0f000_4⟩, ⟨⟨by decide, by decide, by decide, f_f00000f0f0_4⟩, ⟨⟨by decide, by decide, by decide, f_a000a0a0a0a0a0_4⟩, ⟨⟨by decide, by decide, by decide, f_c000c0c0c0c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_50005050005000_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ff00f000ff00f0_6 : LowU true 0xff00f000ff00f0 target 6 :=
  prove_lowU true true 0xff00f000ff00f0 target 0xca008000fa00f0 (points 0x35007000050000)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f00000000f0000_3 : LowU true 0xf00000000f0000 target 3 :=
  prove_lowU true false 0xf00000000f0000 target 0x30000000050000 (points 0xc00000000a0000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_77007700000000_4 : LowU true 0x77007700000000 target 4 :=
  prove_lowU true false 0x77007700000000 target 0x35007500000000 (points 0x42000200000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_8888cccc_6 : LowU true 0x8888cccc target 6 :=
  prove_lowU true true 0x8888cccc target 0x8888cc8 (points 0x80004004)
    [0x4444] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, True.intro⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f3f3f3f3_7 : LowU true 0xf3f3f3f3 target 7 :=
  prove_lowU true true 0xf3f3f3f3 target 0x33f2a3f2 (points 0xc0015001)
    [0x1111, 0xf000f000] [3, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_f000f000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c3c3_4 : LowU true 0xc3c3 target 4 :=
  prove_lowU true true 0xc3c3 target 0x83c2 (points 0x4001)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c3c30000_4 : LowU true 0xc3c30000 target 4 :=
  prove_lowU true true 0xc3c30000 target 0x3c20000 (points 0xc0010000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_41414141_3 : LowU true 0x41414141 target 3 :=
  prove_lowU true false 0x41414141 target 0x40014001 (points 0x1400140)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c3c3c3c3_6 : LowU true 0xc3c3c3c3 target 6 :=
  prove_lowU true true 0xc3c3c3c3 target 0x3c283c2 (points 0xc0014001)
    [0xc3c3, 0xc3c30000, 0x41414141] [4, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c3c3_4⟩, ⟨⟨by decide, by decide, by decide, f_c3c30000_4⟩, ⟨⟨by decide, by decide, by decide, f_41414141_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f300f300f300f3_6 : LowU true 0xf300f300f300f3 target 6 :=
  prove_lowU true true 0xf300f300f300f3 target 0xc2008200f200f2 (points 0x31007100010001)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ee000000ee_4 : LowU true 0xee000000ee target 4 :=
  prove_lowU true true 0xee000000ee target 0x8a000000ea (points 0x6400000004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_303000003030_3 : LowU true 0x303000003030 target 3 :=
  prove_lowU true false 0x303000003030 target 0x103000001000 (points 0x200000002030)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_303000000303_4 : LowU true 0x303000000303 target 4 :=
  prove_lowU true false 0x303000000303 target 0x103000000001 (points 0x200000000302)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_303000003333_6 : LowU true 0x303000003333 target 6 :=
  prove_lowU true true 0x303000003333 target 0x200000002332 (points 0x103000001001)
    [0x1111, 0x303000003030, 0x303000000303] [3, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_303000003030_3⟩, ⟨⟨by decide, by decide, by decide, f_303000000303_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050505000005050_6 : LowU true 0x5050505000005050 target 6 :=
  prove_lowU true false 0x5050505000005050 target 0x4010505000005000 (points 0x1040000000000050)
    [0x5050000000000000] [3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, True.intro⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_2020101020201010_3 : LowU true 0x2020101020201010 target 3 :=
  prove_lowU true false 0x2020101020201010 target 0x20101000001000 (points 0x2000000020200010)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a05050a0a05050_6 : LowU true 0xa0a05050a0a05050 target 6 :=
  prove_lowU true false 0xa0a05050a0a05050 target 0x8020505080005000 (points 0x2080000020a00050)
    [0xa0a0000000000000, 0x2020101020201010] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_2020101020201010_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_30300003030_4 : LowU true 0x30300003030 target 4 :=
  prove_lowU true true 0x30300003030 target 0x30200002030 (points 0x100001000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_333300003030_6 : LowU true 0x333300003030 target 6 :=
  prove_lowU true true 0x333300003030 target 0x230200002030 (points 0x103100001000)
    [0x333300000000, 0x303000003030, 0x30300003030] [4, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_303000003030_3⟩, ⟨⟨by decide, by decide, by decide, f_30300003030_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050505050505050_6 : LowU true 0x5050505050505050 target 6 :=
  prove_lowU true false 0x5050505050505050 target 0x4010505040005000 (points 0x1040000010500050)
    [0x5050505000005050] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050505000005050_6⟩, True.intro⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050505055555555_8 : LowU true 0x5050505055555555 target 8 :=
  prove_lowU true false 0x5050505055555555 target 0x4010505040055005 (points 0x1040000015500550)
    [0x5050505050505050, 0x5050000000000000, 0x1111, 0x4444] [6, 3, 3, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050505050505050_6⟩, ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_4444_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1010101010101010_3 : LowU true 0x1010101010101010 target 3 :=
  prove_lowU true false 0x1010101010101010 target 0x10101000001000 (points 0x1000000010100010)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_4040404010101010_4 : LowU true 0x4040404010101010 target 4 :=
  prove_lowU true false 0x4040404010101010 target 0x4000404000001000 (points 0x40000010100010)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ffff3333_7 : LowU true 0xffff3333 target 7 :=
  prove_lowU true true 0xffff3333 target 0x3ffa2332 (points 0xc0051001)
    [0x44440000, 0x3333] [3, 4] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, ⟨⟨by decide, by decide, by decide, f_3333_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a000005050_4 : LowU true 0xa0a000005050 target 4 :=
  prove_lowU true true 0xa0a000005050 target 0xa08000000050 (points 0x2000005000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_2020202010101010_4 : LowU true 0x2020202010101010 target 4 :=
  prove_lowU true true 0x2020202010101010 target 0x2000200010100010 (points 0x20002000001000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a000a00050005000_3 : LowU true 0xa000a00050005000 target 3 :=
  prove_lowU true false 0xa000a00050005000 target 0x8000000040005000 (points 0x2000a00010000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a0a0a050505050_7 : LowU true 0xa0a0a0a050505050 target 7 :=
  prove_lowU true true 0xa0a0a0a050505050 target 0x2080a08010500050 (points 0x8020002040005000)
    [0xa0a0000000000000, 0xa0a000005050, 0x2020202010101010, 0xa000a00050005000] [3, 4, 4, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a000005050_4⟩, ⟨⟨by decide, by decide, by decide, f_2020202010101010_4⟩, ⟨⟨by decide, by decide, by decide, f_a000a00050005000_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_222200001111_5 : LowU true 0x222200001111 target 5 :=
  prove_lowU true true 0x222200001111 target 0x220200000110 (points 0x2000001001)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_aa00000055_4 : LowU true 0xaa00000055 target 4 :=
  prove_lowU true true 0xaa00000055 target 0x8a00000050 (points 0x2000000005)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_aaaa00005555_7 : LowU true 0xaaaa00005555 target 7 :=
  prove_lowU true true 0xaaaa00005555 target 0xaa8a00000550 (points 0x2000005005)
    [0x222200001111, 0x4444, 0xaa00000055, 0xa0a000005050] [5, 3, 4, 4] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_222200001111_5⟩, ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_aa00000055_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a000005050_4⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_8888888844444444_6 : LowU true 0x8888888844444444 target 6 :=
  prove_lowU true true 0x8888888844444444 target 0x888888804400440 (points 0x8000000040044004)
    [0x4444, 0x44440000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55550000_4 : LowU true 0x55550000 target 4 :=
  prove_lowU true true 0x55550000 target 0x15500000 (points 0x40050000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_aaaaaaaa55555555_9 : LowU true 0xaaaaaaaa55555555 target 9 :=
  prove_lowU true true 0xaaaaaaaa55555555 target 0x2a8aaa8a15500550 (points 0x8020002040055005)
    [0xa0a0a0a050505050, 0xaaaa00005555, 0x8888888844444444, 0x222200001111, 0x55550000, 0xaaaa000000000000] [7, 7, 6, 5, 4, 4] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0a0a050505050_7⟩, ⟨⟨by decide, by decide, by decide, f_aaaa00005555_7⟩, ⟨⟨by decide, by decide, by decide, f_8888888844444444_6⟩, ⟨⟨by decide, by decide, by decide, f_222200001111_5⟩, ⟨⟨by decide, by decide, by decide, f_55550000_4⟩, ⟨⟨by decide, by decide, by decide, f_aaaa000000000000_4⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_30000300300003_3 : LowU true 0x30000300300003 target 3 :=
  prove_lowU true false 0x30000300300003 target 0x30000100000001 (points 0x200300002)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_333300_4 : LowU true 0x333300 target 4 :=
  prove_lowU true true 0x333300 target 0x322300 (points 0x11000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_33330000000000_4 : LowU true 0x33330000000000 target 4 :=
  prove_lowU true false 0x33330000000000 target 0x31100000000000 (points 0x2230000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f000f0f000000000_5 : LowU true 0xf000f0f000000000 target 5 :=
  prove_lowU true false 0xf000f0f000000000 target 0xc000507000000000 (points 0x3000a08000000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f000f0f0f000f0f0_7 : LowU true 0xf000f0f0f000f0f0 target 7 :=
  prove_lowU true true 0xf000f0f0f000f0f0 target 0x3000a0803000a0f0 (points 0xc0005070c0005000)
    [0xf000f0f000000000, 0xf000f000, 0x303000003030, 0xf00000f0f0] [5, 3, 3, 4] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f000f0f000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_f000f000_3⟩, ⟨⟨by decide, by decide, by decide, f_303000003030_3⟩, ⟨⟨by decide, by decide, by decide, f_f00000f0f0_4⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_11110000111100_4 : LowU true 0x11110000111100 target 4 :=
  prove_lowU true false 0x11110000111100 target 0x11100000011000 (points 0x10000100100)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_33000000330000_3 : LowU true 0x33000000330000 target 3 :=
  prove_lowU true false 0x33000000330000 target 0x31000000010000 (points 0x2000000320000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_33330000333300_6 : LowU true 0x33330000333300 target 6 :=
  prove_lowU true true 0x33330000333300 target 0x2230000322300 (points 0x31100000011000)
    [0x333300, 0x11110000111100, 0x33330000000000, 0x33000000330000] [4, 4, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_333300_4⟩, ⟨⟨by decide, by decide, by decide, f_11110000111100_4⟩, ⟨⟨by decide, by decide, by decide, f_33330000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_33000000330000_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_666600000000_4 : LowU true 0x666600000000 target 4 :=
  prove_lowU true false 0x666600000000 target 0x406400000000 (points 0x260200000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_6600000066_3 : LowU true 0x6600000066 target 3 :=
  prove_lowU true false 0x6600000066 target 0x6400000004 (points 0x200000062)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_666600006666_6 : LowU true 0x666600006666 target 6 :=
  prove_lowU true true 0x666600006666 target 0x260200002662 (points 0x406400004004)
    [0x4444, 0x666600000000, 0x6600000066] [3, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_666600000000_4⟩, ⟨⟨by decide, by decide, by decide, f_6600000066_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f00f0000_3 : LowU true 0xf00f0000 target 3 :=
  prove_lowU true false 0xf00f0000 target 0xc0050000 (points 0x300a0000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_bbbb00000000_5 : LowU true 0xbbbb00000000 target 5 :=
  prove_lowU true true 0xbbbb00000000 target 0xab8a00000000 (points 0x103100000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_33ff00000000_5 : LowU true 0x33ff00000000 target 5 :=
  prove_lowU true false 0x33ff00000000 target 0x107500000000 (points 0x238a00000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55555500000000_4 : LowU true 0x55555500000000 target 4 :=
  prove_lowU true false 0x55555500000000 target 0x15505500000000 (points 0x40050000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cccccc00000000_4 : LowU true 0xcccccc00000000 target 4 :=
  prove_lowU true true 0xcccccc00000000 target 0xc88c8800000000 (points 0x4404400000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ffffff00000000_7 : LowU true 0xffffff00000000 target 7 :=
  prove_lowU true true 0xffffff00000000 target 0xcaaf8a00000000 (points 0x35507500000000)
    [0x333300000000, 0xbbbb00000000, 0x33ff00000000, 0xff000000000000, 0x55555500000000, 0x77007700000000, 0xcccccc00000000] [4, 5, 5, 3, 4, 4, 4] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_bbbb00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_33ff00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_55555500000000_4⟩, ⟨⟨by decide, by decide, by decide, f_77007700000000_4⟩, ⟨⟨by decide, by decide, by decide, f_cccccc00000000_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_fcfc0000fcfc_7 : LowU true 0xfcfc0000fcfc target 7 :=
  prove_lowU true true 0xfcfc0000fcfc target 0xac880000acf8 (points 0x507400005004)
    [0x4444, 0x303000003030, 0xf00000f0f0] [3, 3, 4] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_303000003030_3⟩, ⟨⟨by decide, by decide, by decide, f_f00000f0f0_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_111100001111_4 : LowU true 0x111100001111 target 4 :=
  prove_lowU true false 0x111100001111 target 0x101100001001 (points 0x10000000110)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f5f50000f5f5_7 : LowU true 0xf5f50000f5f5 target 7 :=
  prove_lowU true true 0xf5f50000f5f5 target 0xa5800000a5f0 (points 0x507500005005)
    [0x4444, 0x111100001111, 0x303000003030] [3, 4, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_111100001111_4⟩, ⟨⟨by decide, by decide, by decide, f_303000003030_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5555111100000000_6 : LowU true 0x5555111100000000 target 6 :=
  prove_lowU true false 0x5555111100000000 target 0x4015101100000000 (points 0x1540010000000000)
    [0x5050000000000000, 0x4444000000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cccc000000000000_4 : LowU true 0xcccc000000000000 target 4 :=
  prove_lowU true true 0xcccc000000000000 target 0xcc8000000000000 (points 0xc004000000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ffff333300000000_8 : LowU true 0xffff333300000000 target 8 :=
  prove_lowU true true 0xffff333300000000 target 0x3fca230200000000 (points 0xc035103100000000)
    [0xfcfc000000000000, 0x5555111100000000, 0xf0ff000000000000, 0xafaf000000000000, 0x333300000000, 0xcccc000000000000] [6, 6, 6, 6, 4, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fcfc000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_5555111100000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0ff000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_afaf000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_cccc000000000000_4⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55ff000000000000_6 : LowU true 0x55ff000000000000 target 6 :=
  prove_lowU true true 0x55ff000000000000 target 0x15ca000000000000 (points 0x4035000000000000)
    [0x5050000000000000, 0x4444000000000000] [3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ffffcccc00000000_8 : LowU true 0xffffcccc00000000 target 8 :=
  prove_lowU true true 0xffffcccc00000000 target 0x3fca8c8800000000 (points 0xc035404400000000)
    [0x55ff000000000000, 0xf0f0c0c000000000, 0xccccc0c000000000] [6, 6, 6] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_55ff000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0f0c0c000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_ccccc0c000000000_6⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_55000055_4 : LowU true 0x55000055 target 4 :=
  prove_lowU true true 0x55000055 target 0x15000050 (points 0x40000005)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cccc_4 : LowU true 0xcccc target 4 :=
  prove_lowU true true 0xcccc target 0x8cc8 (points 0x4004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_444400004444_4 : LowU true 0x444400004444 target 4 :=
  prove_lowU true false 0x444400004444 target 0x404400004004 (points 0x40000000440)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c0cccc00000000_5 : LowU true 0xc0c0cccc00000000 target 5 :=
  prove_lowU true true 0xc0c0cccc00000000 target 0xc08c8800000000 (points 0xc000404400000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c0ccccc0c0cccc_7 : LowU true 0xc0c0ccccc0c0cccc target 7 :=
  prove_lowU true true 0xc0c0ccccc0c0cccc target 0xc08c8800c08cc8 (points 0xc0004044c0004004)
    [0xcccc, 0x444400004444, 0xc0c0cccc00000000, 0xc0c0c0c000000000] [4, 4, 5, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc_4⟩, ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c0cccc00000000_5⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f00000f0f00000_3 : LowU true 0xf00000f0f00000 target 3 :=
  prove_lowU true true 0xf00000f0f00000 target 0xc0000030f00000 (points 0x300000c0000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_eeee00000000_5 : LowU true 0xeeee00000000 target 5 :=
  prove_lowU true true 0xeeee00000000 target 0xae8a00000000 (points 0x406400000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_eeee0000eeee_7 : LowU true 0xeeee0000eeee target 7 :=
  prove_lowU true true 0xeeee0000eeee target 0xae8a0000aeea (points 0x406400004004)
    [0xcccc, 0x444400004444, 0xeeee00000000] [4, 4, 5] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc_4⟩, ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_eeee00000000_5⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050555550505555_8 : LowU true 0x5050555550505555 target 8 :=
  prove_lowU true false 0x5050555550505555 target 0x4010505540005005 (points 0x1040050010500550)
    [0x5050505050505050, 0x5050000000000000, 0x1111, 0x4444] [6, 3, 3, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050505050505050_6⟩, ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_4444_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_2222111100000000_4 : LowU true 0x2222111100000000 target 4 :=
  prove_lowU true false 0x2222111100000000 target 0x20101100000000 (points 0x2202010000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0000f00000000_3 : LowU true 0xf0000f00000000 target 3 :=
  prove_lowU true false 0xf0000f00000000 target 0x30000500000000 (points 0xc0000a00000000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0f0c0f0c0f0c0f0_6 : LowU true 0xc0f0c0f0c0f0c0f0 target 6 :=
  prove_lowU true true 0xc0f0c0f0c0f0c0f0 target 0xc0808000f080f0 (points 0xc0304070c0004000)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0c0f0c0f0c0f0c0_6 : LowU true 0xf0c0f0c0f0c0f0c0 target 6 :=
  prove_lowU true true 0xf0c0f0c0f0c0f0c0 target 0x30c0a08030c0a0c0 (points 0xc0005040c0005000)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f030f030f030f030_6 : LowU true 0xf030f030f030f030 target 6 :=
  prove_lowU true false 0xf030f030f030f030 target 0xc0305030c0005000 (points 0x3000a0003030a030)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a00000a0a00000_4 : LowU true 0xa0a00000a0a00000 target 4 :=
  prove_lowU true true 0xa0a00000a0a00000 target 0x2080000020a00000 (points 0x8020000080000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_bbbb0000bbbb0000_7 : LowU true 0xbbbb0000bbbb0000 target 7 :=
  prove_lowU true true 0xbbbb0000bbbb0000 target 0x3b8a00003bba0000 (points 0x8031000080010000)
    [0xaaaa000000000000, 0xa0a00000a0a00000, 0x33000000330000] [4, 4, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aaaa000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a00000a0a00000_4⟩, ⟨⟨by decide, by decide, by decide, f_33000000330000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c00c0c00000000_4 : LowU true 0xc0c00c0c00000000 target 4 :=
  prove_lowU true true 0xc0c00c0c00000000 target 0xc00c0800000000 (points 0xc000000400000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f00f0f00000000_6 : LowU true 0xf0f00f0f00000000 target 6 :=
  prove_lowU true true 0xf0f00f0f00000000 target 0x30c00f0a00000000 (points 0xc030000500000000)
    [0x5050000000000000, 0xa0a0000000000000, 0xc0c00c0c00000000] [3, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c00c0c00000000_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1100111111001111_5 : LowU true 0x1100111111001111 target 5 :=
  prove_lowU true true 0x1100111111001111 target 0x1100010011000110 (points 0x101100001001)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_33331111_5 : LowU true 0x33331111 target 5 :=
  prove_lowU true true 0x33331111 target 0x33320110 (points 0x11001)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3333111133331111_7 : LowU true 0x3333111133331111 target 7 :=
  prove_lowU true true 0x3333111133331111 target 0x3302010033320110 (points 0x31101100011001)
    [0x1100111111001111, 0x33331111, 0x33000000330000, 0x1010101010101010] [5, 5, 3, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1100111111001111_5⟩, ⟨⟨by decide, by decide, by decide, f_33331111_5⟩, ⟨⟨by decide, by decide, by decide, f_33000000330000_3⟩, ⟨⟨by decide, by decide, by decide, f_1010101010101010_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_22001100220011_3 : LowU true 0x22001100220011 target 3 :=
  prove_lowU true false 0x22001100220011 target 0x20001100000001 (points 0x2000000220010)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_2222111122221111_6 : LowU true 0x2222111122221111 target 6 :=
  prove_lowU true true 0x2222111122221111 target 0x2202010022220110 (points 0x20101100001001)
    [0x1111, 0x2222111100000000, 0x22001100220011] [3, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1111_3⟩, ⟨⟨by decide, by decide, by decide, f_2222111100000000_4⟩, ⟨⟨by decide, by decide, by decide, f_22001100220011_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c000c00030003000_3 : LowU true 0xc000c00030003000 target 3 :=
  prove_lowU true false 0xc000c00030003000 target 0xc000400000001000 (points 0x800030002000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc33_4 : LowU true 0xcc33 target 4 :=
  prove_lowU true true 0xcc33 target 0x8c32 (points 0x4001)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_441100004411_4 : LowU true 0x441100004411 target 4 :=
  prove_lowU true false 0x441100004411 target 0x401100004001 (points 0x40000000410)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc3300000000_4 : LowU true 0xcc3300000000 target 4 :=
  prove_lowU true false 0xcc3300000000 target 0x403100000000 (points 0x8c0200000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc330000cc33_6 : LowU true 0xcc330000cc33 target 6 :=
  prove_lowU true true 0xcc330000cc33 target 0x8c0200008c32 (points 0x403100004001)
    [0xcc33, 0x441100004411, 0xcc3300000000, 0x3300000033] [4, 4, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc33_4⟩, ⟨⟨by decide, by decide, by decide, f_441100004411_4⟩, ⟨⟨by decide, by decide, by decide, f_cc3300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_3300000033_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ccff0000ccff_7 : LowU true 0xccff0000ccff target 7 :=
  prove_lowU true true 0xccff0000ccff target 0x8c8a00008cfa (points 0x407500004005)
    [0xcccc, 0x444400004444, 0xcc330000cc33] [4, 4, 6] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccc_4⟩, ⟨⟨by decide, by decide, by decide, f_444400004444_4⟩, ⟨⟨by decide, by decide, by decide, f_cc330000cc33_6⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c0f0f000000000_5 : LowU true 0xc0c0f0f000000000 target 5 :=
  prove_lowU true false 0xc0c0f0f000000000 target 0xc000507000000000 (points 0xc0a08000000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0ccc0ccc0ccc0cc_6 : LowU true 0xc0ccc0ccc0ccc0cc target 6 :=
  prove_lowU true true 0xc0ccc0ccc0ccc0cc target 0xc8808800c880c8 (points 0xc0044044c0044004)
    [] [] 5
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1155115500000000_4 : LowU true 0x1155115500000000 target 4 :=
  prove_lowU true false 0x1155115500000000 target 0x15105500000000 (points 0x1140010000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c030303030_6 : LowU true 0xc0c0c0c030303030 target 6 :=
  prove_lowU true true 0xc0c0c0c030303030 target 0xc0808030302030 (points 0xc000404000001000)
    [0x4040404010101010, 0xc0c0c0c000000000, 0xc000c00030003000] [4, 3, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040404010101010_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c000c00030003000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_8c8c8c8c_4 : LowU true 0x8c8c8c8c target 4 :=
  prove_lowU true true 0x8c8c8c8c target 0xc888c88 (points 0x80040004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_80c080c080c080c0_4 : LowU true 0x80c080c080c080c0 target 4 :=
  prove_lowU true true 0x80c080c080c080c0 target 0xc0808000c080c0 (points 0x8000004080000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5040504050405040_4 : LowU true 0x5040504050405040 target 4 :=
  prove_lowU true false 0x5040504050405040 target 0x4000504040005000 (points 0x1040000010400040)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_11441144_4 : LowU true 0x11441144 target 4 :=
  prove_lowU true true 0x11441144 target 0x11400140 (points 0x41004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_8040804080408040_4 : LowU true 0x8040804080408040 target 4 :=
  prove_lowU true true 0x8040804080408040 target 0x40800000408040 (points 0x8000004080000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1111000011111111_5 : LowU true 0x1111000011111111 target 5 :=
  prove_lowU true true 0x1111000011111111 target 0x1100000011100110 (points 0x11000000011001)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_114400001144_4 : LowU true 0x114400001144 target 4 :=
  prove_lowU true false 0x114400001144 target 0x104400001004 (points 0x10000000140)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_101010110101010_4 : LowU true 0x101010110101010 target 4 :=
  prove_lowU true true 0x101010110101010 target 0x100010010100010 (points 0x1000100001000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1155115511551155_7 : LowU true 0x1155115511551155 target 7 :=
  prove_lowU true false 0x1155115511551155 target 0x15105500051005 (points 0x1140010011500150)
    [0x1111000011111111, 0x1010101010101010, 0x1155115500000000, 0x11441144, 0x114400001144, 0x11110000111100, 0x101010110101010] [5, 3, 4, 4, 4, 4, 4] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1111000011111111_5⟩, ⟨⟨by decide, by decide, by decide, f_1010101010101010_3⟩, ⟨⟨by decide, by decide, by decide, f_1155115500000000_4⟩, ⟨⟨by decide, by decide, by decide, f_11441144_4⟩, ⟨⟨by decide, by decide, by decide, f_114400001144_4⟩, ⟨⟨by decide, by decide, by decide, f_11110000111100_4⟩, ⟨⟨by decide, by decide, by decide, f_101010110101010_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_9900990000000000_4 : LowU true 0x9900990000000000 target 4 :=
  prove_lowU true true 0x9900990000000000 target 0x1900890000000000 (points 0x8000100000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_9999000000000000_4 : LowU true 0x9999000000000000 target 4 :=
  prove_lowU true true 0x9999000000000000 target 0x1988000000000000 (points 0x8011000000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_9999999900000000_6 : LowU true 0x9999999900000000 target 6 :=
  prove_lowU true true 0x9999999900000000 target 0x1988898800000000 (points 0x8011101100000000)
    [0x9900990000000000, 0x9999000000000000, 0x9090909000000000] [4, 4, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_9900990000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_9999000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_9090909000000000_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3333330000000000_5 : LowU true 0x3333330000000000 target 5 :=
  prove_lowU true true 0x3333330000000000 target 0x3302230000000000 (points 0x31100000000000)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_bbbbbbbb00000000_8 : LowU true 0xbbbbbbbb00000000 target 8 :=
  prove_lowU true true 0xbbbbbbbb00000000 target 0x3b8aab8a00000000 (points 0x8031103100000000)
    [0xb0b0b0b000000000, 0xa0a0000000000000, 0x333300000000, 0x9999999900000000, 0x3333330000000000] [6, 3, 4, 6, 5] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_b0b0b0b000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_9999999900000000_6⟩, ⟨⟨by decide, by decide, by decide, f_3333330000000000_5⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_11331133_5 : LowU true 0x11331133 target 5 :=
  prove_lowU true true 0x11331133 target 0x11320132 (points 0x11001)
    [] [] 4
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1133113311331133_7 : LowU true 0x1133113311331133 target 7 :=
  prove_lowU true true 0x1133113311331133 target 0x1102010211320132 (points 0x31103100011001)
    [0x1100111111001111, 0x11331133, 0x3300000033, 0x33000000330000, 0x1010101010101010] [5, 5, 3, 3, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_1100111111001111_5⟩, ⟨⟨by decide, by decide, by decide, f_11331133_5⟩, ⟨⟨by decide, by decide, by decide, f_3300000033_3⟩, ⟨⟨by decide, by decide, by decide, f_33000000330000_3⟩, ⟨⟨by decide, by decide, by decide, f_1010101010101010_3⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c040c040c040c040_4 : LowU true 0xc040c040c040c040 target 4 :=
  prove_lowU true false 0xc040c040c040c040 target 0xc0004040c0004000 (points 0x40800000408040)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_eeeeeeee00000000_8 : LowU true 0xeeeeeeee00000000 target 8 :=
  prove_lowU true true 0xeeeeeeee00000000 target 0x2ecaae8a00000000 (points 0xc024406400000000)
    [0xe0e0e0e000000000, 0xcccccc0000000000, 0xa0a0000000000000, 0x4444000000000000] [6, 6, 3, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_e0e0e0e000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_cccccc0000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_88cc88cc_4 : LowU true 0x88cc88cc target 4 :=
  prove_lowU true true 0x88cc88cc target 0x8c888c8 (points 0x80040004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_b0b0b0b0_4 : LowU true 0xb0b0b0b0 target 4 :=
  prove_lowU true true 0xb0b0b0b0 target 0x30b0a0b0 (points 0x80001000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0ccc0cc_4 : LowU true 0xc0ccc0cc target 4 :=
  prove_lowU true true 0xc0ccc0cc target 0xc880c8 (points 0xc0044004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_fcfcfcfc_8 : LowU true 0xfcfcfcfc target 8 :=
  prove_lowU true true 0xfcfcfcfc target 0x3cf8acf8 (points 0xc0045004)
    [0xcccccc00, 0x4444, 0x44440000, 0xcccc, 0xf000f000, 0x88cc88cc, 0x8c8c8c8c, 0xb0b0b0b0, 0xc0ccc0cc, 0xcc0ccc0c] [6, 3, 3, 4, 3, 4, 4, 4, 4, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cccccc00_6⟩, ⟨⟨by decide, by decide, by decide, f_4444_3⟩, ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, ⟨⟨by decide, by decide, by decide, f_cccc_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f000_3⟩, ⟨⟨by decide, by decide, by decide, f_88cc88cc_4⟩, ⟨⟨by decide, by decide, by decide, f_8c8c8c8c_4⟩, ⟨⟨by decide, by decide, by decide, f_b0b0b0b0_4⟩, ⟨⟨by decide, by decide, by decide, f_c0ccc0cc_4⟩, ⟨⟨by decide, by decide, by decide, f_cc0ccc0c_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ffff000033330000_8 : LowU true 0xffff000033330000 target 8 :=
  prove_lowU true true 0xffff000033330000 target 0x3fca000033320000 (points 0xc035000000010000)
    [0xaaff000000000000, 0xafaf000000000000, 0x5050000000000000, 0xa0a0000000000000, 0x4444000000000000, 0xff000000000000, 0x33000000330000] [6, 6, 3, 3, 3, 3, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aaff000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_afaf000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4444000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_ff000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_33000000330000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_4040404004040404_4 : LowU true 0x4040404004040404 target 4 :=
  prove_lowU true false 0x4040404004040404 target 0x4000404000040004 (points 0x40000004000400)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050505005050505_6 : LowU true 0x5050505005050505 target 6 :=
  prove_lowU true false 0x5050505005050505 target 0x4010505000050005 (points 0x1040000005000500)
    [0x5050000000000000, 0x4040404004040404] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_4040404004040404_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c000000c0c0000_4 : LowU true 0xc0c000000c0c0000 target 4 :=
  prove_lowU true true 0xc0c000000c0c0000 target 0xc000000c080000 (points 0xc000000000040000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f000000f0f0000_6 : LowU true 0xf0f000000f0f0000 target 6 :=
  prove_lowU true true 0xf0f000000f0f0000 target 0x30c000000f0a0000 (points 0xc030000000050000)
    [0x5050000000000000, 0xa0a0000000000000, 0xc0c000000c0c0000] [3, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_c0c000000c0c0000_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c0c0c00c0c0c0c_6 : LowU true 0xc0c0c0c00c0c0c0c target 6 :=
  prove_lowU true true 0xc0c0c0c00c0c0c0c target 0xc080800c080c08 (points 0xc000404000040004)
    [0x4040404004040404, 0xc0c000000c0c0000, 0xc0c0c0c000000000] [4, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4040404004040404_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c000000c0c0000_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_a0a000000a0a0000_4 : LowU true 0xa0a000000a0a0000 target 4 :=
  prove_lowU true true 0xa0a000000a0a0000 target 0x208000000a0a0000 (points 0x8020000000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0f00f0f0f0f_9 : LowU true 0xf0f0f0f00f0f0f0f target 9 :=
  prove_lowU true true 0xf0f0f0f00f0f0f0f target 0x30c0a0800f0a0f0a (points 0xc030507000050005)
    [0x5050505005050505, 0xf0f000000f0f0000, 0xf050f05000000000, 0xf0f0f00000000000, 0xc0c0c0c00c0c0c0c, 0xa0a0a0a000000000, 0x303000000303, 0x4040404004040404, 0xa0a000000a0a0000] [6, 6, 6, 6, 6, 4, 4, 4, 4] 8
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050505005050505_6⟩, ⟨⟨by decide, by decide, by decide, f_f0f000000f0f0000_6⟩, ⟨⟨by decide, by decide, by decide, f_f050f05000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_f0f0f00000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c00c0c0c0c_6⟩, ⟨⟨by decide, by decide, by decide, f_a0a0a0a000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_303000000303_4⟩, ⟨⟨by decide, by decide, by decide, f_4040404004040404_4⟩, ⟨⟨by decide, by decide, by decide, f_a0a000000a0a0000_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc00000000cc_4 : LowU true 0xcc00000000cc target 4 :=
  prove_lowU true true 0xcc00000000cc target 0x8c00000000c8 (points 0x400000000004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc00000000cc0000_4 : LowU true 0xcc00000000cc0000 target 4 :=
  prove_lowU true true 0xcc00000000cc0000 target 0xc00000000c80000 (points 0xc000000000040000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_4400440000440044_3 : LowU true 0x4400440000440044 target 3 :=
  prove_lowU true false 0x4400440000440044 target 0x4000400000040004 (points 0x400040000400040)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc00cc0000cc00cc_6 : LowU true 0xcc00cc0000cc00cc target 6 :=
  prove_lowU true true 0xcc00cc0000cc00cc target 0xc008c0000c800c8 (points 0xc000400000040004)
    [0xcc00000000cc, 0xcc00000000cc0000, 0x4400440000440044] [4, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00000000cc_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00000000cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_4400440000440044_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1100110000110011_4 : LowU true 0x1100110000110011 target 4 :=
  prove_lowU true true 0x1100110000110011 target 0x1100010000100010 (points 0x100000010001)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5500000000550000_4 : LowU true 0x5500000000550000 target 4 :=
  prove_lowU true true 0x5500000000550000 target 0x1500000000500000 (points 0x4000000000050000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_bb00bb0000000000_4 : LowU true 0xbb00bb0000000000 target 4 :=
  prove_lowU true true 0xbb00bb0000000000 target 0x3b00ab0000000000 (points 0x8000100000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ff00ff0000ff00ff_8 : LowU true 0xff00ff0000ff00ff target 8 :=
  prove_lowU true true 0xff00ff0000ff00ff target 0x3f00af0000fa00fa (points 0xc000500000050005)
    [0xcc00cc0000cc00cc, 0x330000000033, 0x1100110000110011, 0x5500000000550000, 0xcc00000000cc0000, 0xf000f00000000000, 0xbb00bb0000000000] [6, 4, 4, 4, 4, 3, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cc00cc0000cc00cc_6⟩, ⟨⟨by decide, by decide, by decide, f_330000000033_4⟩, ⟨⟨by decide, by decide, by decide, f_1100110000110011_4⟩, ⟨⟨by decide, by decide, by decide, f_5500000000550000_4⟩, ⟨⟨by decide, by decide, by decide, f_cc00000000cc0000_4⟩, ⟨⟨by decide, by decide, by decide, f_f000f00000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_bb00bb0000000000_4⟩, True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3030000000003030_4 : LowU true 0x3030000000003030 target 4 :=
  prove_lowU true true 0x3030000000003030 target 0x3000000000002030 (points 0x30000000001000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f000000000f0f0_6 : LowU true 0xf0f000000000f0f0 target 6 :=
  prove_lowU true true 0xf0f000000000f0f0 target 0x30c000000000a0f0 (points 0xc030000000005000)
    [0x5050000000000000, 0xa0a0000000000000, 0x3030000000003030] [3, 3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_3030000000003030_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f0f0f00000f0f0_8 : LowU true 0xf0f0f0f00000f0f0 target 8 :=
  prove_lowU true true 0xf0f0f0f00000f0f0 target 0x30c0a0800000a0f0 (points 0xc030507000005000)
    [0xb0b0b0b000000000, 0x5050000000000000, 0xa0a0000000000000, 0xf0f000000000f0f0, 0xc0c0f0f000000000, 0xf000f00000000000] [6, 3, 3, 6, 5, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_b0b0b0b000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_f0f000000000f0f0_6⟩, ⟨⟨by decide, by decide, by decide, f_c0c0f0f000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_f000f00000000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_404404004044040_4 : LowU true 0x404404004044040 target 4 :=
  prove_lowU true false 0x404404004044040 target 0x4404000044000 (points 0x400000004000040)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ccccc0c0ccccc0c0_8 : LowU true 0xccccc0c0ccccc0c0 target 8 :=
  prove_lowU true true 0xccccc0c0ccccc0c0 target 0xcc880800cc880c0 (points 0xc0044040c0044000)
    [0xccccc0c000000000, 0xccccc0c0, 0x44440000, 0x404404004044040, 0x8040804080408040] [6, 6, 3, 4, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_ccccc0c000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_ccccc0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_44440000_3⟩, ⟨⟨by decide, by decide, by decide, f_404404004044040_4⟩, ⟨⟨by decide, by decide, by decide, f_8040804080408040_4⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_cc00ff00000000_4 : LowU true 0xcc00ff00000000 target 4 :=
  prove_lowU true false 0xcc00ff00000000 target 0x4007500000000 (points 0xc8008a00000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_ee00ee00000000_4 : LowU true 0xee00ee00000000 target 4 :=
  prove_lowU true true 0xee00ee00000000 target 0xca008a00000000 (points 0x24006400000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_88cc88cc00000000_4 : LowU true 0x88cc88cc00000000 target 4 :=
  prove_lowU true true 0x88cc88cc00000000 target 0x8c8888800000000 (points 0x8004004400000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_aaffaaff00000000_8 : LowU true 0xaaffaaff00000000 target 8 :=
  prove_lowU true true 0xaaffaaff00000000 target 0x2acaaa8a00000000 (points 0x8035007500000000)
    [0xaaff000000000000, 0xa0f0a0f000000000, 0xa0a0000000000000, 0xcc00ff00000000, 0xee00ee00000000, 0x88cc88cc00000000] [6, 6, 3, 4, 4, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_aaff000000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_a0f0a0f000000000_6⟩, ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_cc00ff00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_ee00ee00000000_4⟩, ⟨⟨by decide, by decide, by decide, f_88cc88cc00000000_4⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_50500505_4 : LowU true 0x50500505 target 4 :=
  prove_lowU true true 0x50500505 target 0x10500500 (points 0x40000005)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_5050050550500505_6 : LowU true 0x5050050550500505 target 6 :=
  prove_lowU true true 0x5050050550500505 target 0x1040050010500500 (points 0x4010000540000005)
    [0x5050000000000000, 0x50500505] [3, 4] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_5050000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_50500505_4⟩, True.intro⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c0c00c0c_4 : LowU true 0xc0c00c0c target 4 :=
  prove_lowU true true 0xc0c00c0c target 0xc00c08 (points 0xc0000004)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_f0f00f0ff0f00f0f_8 : LowU true 0xf0f00f0ff0f00f0f target 8 :=
  prove_lowU true true 0xf0f00f0ff0f00f0f target 0x30c00f0a30f00f0a (points 0xc0300005c0000005)
    [0xf0f00f0f00000000, 0x5050050550500505, 0xa0a00000a0a00000, 0xc0c00c0c, 0x30000300300003, 0xf0000f00000000] [6, 6, 4, 4, 3, 3] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0f00f0f00000000_6⟩, ⟨⟨by decide, by decide, by decide, f_5050050550500505_6⟩, ⟨⟨by decide, by decide, by decide, f_a0a00000a0a00000_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c00c0c_4⟩, ⟨⟨by decide, by decide, by decide, f_30000300300003_3⟩, ⟨⟨by decide, by decide, by decide, f_f0000f00000000_3⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_aaaaffff00000000_8 : LowU true 0xaaaaffff00000000 target 8 :=
  prove_lowU true true 0xaaaaffff00000000 target 0x2a8aaf8a00000000 (points 0x8020507500000000)
    [0xa0a0000000000000, 0x333300000000, 0xaaaa000000000000] [3, 4, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_a0a0000000000000_3⟩, ⟨⟨by decide, by decide, by decide, f_333300000000_4⟩, ⟨⟨by decide, by decide, by decide, f_aaaa000000000000_4⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_88cc000088cc0000_3 : LowU true 0x88cc000088cc0000 target 3 :=
  prove_lowU true true 0x88cc000088cc0000 target 0x8c8000008c80000 (points 0x8004000080040000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_33333300_4 : LowU true 0x33333300 target 4 :=
  prove_lowU true true 0x33333300 target 0x33322300 (points 0x11000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_333000003330000_4 : LowU true 0x333000003330000 target 4 :=
  prove_lowU true true 0x333000003330000 target 0x302000003320000 (points 0x31000000010000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_1111110011111100_4 : LowU true 0x1111110011111100 target 4 :=
  prove_lowU true true 0x1111110011111100 target 0x1100010011100100 (points 0x11100000011000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_2222000011110000_4 : LowU true 0x2222000011110000 target 4 :=
  prove_lowU true true 0x2222000011110000 target 0x2202000011100000 (points 0x20000000010000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_30300000303000_3 : LowU true 0x30300000303000 target 3 :=
  prove_lowU true false 0x30300000303000 target 0x30100000001000 (points 0x200000302000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_2323000023230000_3 : LowU true 0x2323000023230000 target 3 :=
  prove_lowU true true 0x2323000023230000 target 0x2302000023220000 (points 0x21000000010000)
    [] [] 2
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_3333330033333300_7 : LowU true 0x3333330033333300 target 7 :=
  prove_lowU true true 0x3333330033333300 target 0x3302230033322300 (points 0x31100000011000)
    [0x3333330000000000, 0x33000000330000, 0x33333300, 0x333000003330000, 0x1111110011111100, 0x2222000011110000, 0x30300000303000, 0x2323000023230000] [5, 3, 4, 4, 4, 4, 3, 3] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_3333330000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_33000000330000_3⟩, ⟨⟨by decide, by decide, by decide, f_33333300_4⟩, ⟨⟨by decide, by decide, by decide, f_333000003330000_4⟩, ⟨⟨by decide, by decide, by decide, f_1111110011111100_4⟩, ⟨⟨by decide, by decide, by decide, f_2222000011110000_4⟩, ⟨⟨by decide, by decide, by decide, f_30300000303000_3⟩, ⟨⟨by decide, by decide, by decide, f_2323000023230000_3⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_4141414100000000_4 : LowU true 0x4141414100000000 target 4 :=
  prove_lowU true false 0x4141414100000000 target 0x4001404100000000 (points 0x140010000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c3c3000000000000_4 : LowU true 0xc3c3000000000000 target 4 :=
  prove_lowU true true 0xc3c3000000000000 target 0x3c2000000000000 (points 0xc001000000000000)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c3c3c3c300000000_6 : LowU true 0xc3c3c3c300000000 target 6 :=
  prove_lowU true true 0xc3c3c3c300000000 target 0x3c2838200000000 (points 0xc001404100000000)
    [0x4141414100000000, 0xc3c3000000000000, 0xc0c0c0c000000000] [4, 4, 3] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4141414100000000_4⟩, ⟨⟨by decide, by decide, by decide, f_c3c3000000000000_4⟩, ⟨⟨by decide, by decide, by decide, f_c0c0c0c000000000_3⟩, True.intro⟩⟩⟩ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_414100004141_4 : LowU true 0x414100004141 target 4 :=
  prove_lowU true false 0x414100004141 target 0x404100004001 (points 0x10000000140)
    [] [] 3
    (by decide +kernel) True.intro (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma f_c3c3c3c3c3c3c3c3_8 : LowU true 0xc3c3c3c3c3c3c3c3 target 8 :=
  prove_lowU true true 0xc3c3c3c3c3c3c3c3 target 0x3c2838203c283c2 (points 0xc0014041c0014001)
    [0xc3c3c3c300000000, 0xc3c3c3c3, 0xc3c30000, 0x414100004141, 0x80c080c080c080c0, 0xc040c040c040c040] [6, 6, 4, 4, 4, 4] 7
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c3c3c3c300000000_6⟩, ⟨⟨by decide, by decide, by decide, f_c3c3c3c3_6⟩, ⟨⟨by decide, by decide, by decide, f_c3c30000_4⟩, ⟨⟨by decide, by decide, by decide, f_414100004141_4⟩, ⟨⟨by decide, by decide, by decide, f_80c080c080c080c0_4⟩, ⟨⟨by decide, by decide, by decide, f_c040c040c040c040_4⟩, True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end SixInputBounds

namespace SixInputBounds
open TableRestriction

def allFloors (tab : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (small,l)::rest => LowU true small tab l ∧ allFloors tab rest

lemma mem_floor (tab : Nat) (rs : List (Nat × Nat)) (h : allFloors tab rs) :
    ∀ r ∈ rs, LowU true r.1 tab r.2 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with eq | m
    · subst x; exact h.1
    · exact ih h.2 x m

def floors : List (Nat × Nat) := [(0xfcfcfcfc00000000, 8), (0xfcfcfcfc, 8), (0xffff000033330000, 8), (0xeeee000000000000, 6), (0x55005555555555, 8), (0xf0f0f0f00f0f0f0f, 9), (0xf050f05000000000, 6), (0xccccc0c000000000, 6), (0x5454545400000000, 6), (0x333300000033, 6), (0xf0f0ffff00000000, 8), (0xfffff0f000000000, 8), (0xf0fff0ff00000000, 8), (0x4444000000000000, 3), (0xf000f000, 3), (0xf5f5f5f5, 7), (0xff0fff0f, 6), (0x3300003300, 4), (0x5050000000000000, 3), (0x5500ff005500ff, 6), (0xcc0ccc0c00000000, 4), (0xa0a0000000000000, 3), (0xd000d000d000d000, 3), (0xb000b000b000b000, 3), (0xff33ff3300000000, 7), (0xf0a0f0a000000000, 6), (0xaaff000000000000, 6), (0xfcfc000000000000, 6), (0xf3f3f3f300000000, 8), (0xafaf000000000000, 6), (0xb0b0b0b000000000, 6), (0x3300003333, 6), (0x55000055550000, 6), (0xcccccc00, 6), (0xff00ffff, 7), (0xccccc0c0, 6), (0x1111, 3), (0xf000f0f0f0f0f0, 7), (0xf0f0ffff, 7), (0xf0f0f00000000000, 6), (0x4444, 3), (0xa0f0a0f000000000, 6), (0x50005050505050, 5), (0x44440000, 3), (0xff00f000ff00f0, 6), (0xf0ff000000000000, 6), (0xf00000000f0000, 3), (0xcc0ccc0c, 4), (0x77007700000000, 4), (0x8888cccc, 6), (0xe0e0e0e000000000, 6), (0xd0d0d0d000000000, 6), (0xff00ff0000ff00ff, 8), (0x3300000033, 3), (0xf300f300f300f3, 6), (0xee000000ee, 4), (0xc3c3c3c3, 6), (0x5050000055550000, 6), (0x303000003333, 6), (0xf0f0f0f00000f0f0, 8), (0x5050505000005050, 6), (0x5050505055555555, 8), (0xccccc0c0ccccc0c0, 8), (0xaaaaaaaa55555555, 9), (0xffffff0000000000, 8), (0x333300001111, 6), (0x33330000333300, 6), (0xf000f0f0f000f0f0, 7), (0xff000000000000, 3), (0xffffff00000000, 7), (0xf00f0000, 3), (0x333300, 4), (0x33000000330000, 3), (0x303000003030, 3), (0xfcfc0000fcfc, 7), (0x333300003030, 6), (0xaaffaaff00000000, 8), (0xf5f50000f5f5, 7), (0x55000055, 4), (0xf0f0c0c000000000, 6), (0xf00000f0f00000, 3), (0xc0c0ccccc0c0cccc, 7), (0xf0f00f0ff0f00f0f, 8), (0xa0a05050a0a05050, 6), (0x666600006666, 6), (0xeeee0000eeee, 7), (0x5050555550505555, 8), (0xaaaaffff00000000, 8), (0xbbbb0000bbbb0000, 7), (0xffffcccc00000000, 8), (0x3333111133331111, 7), (0x2222111122221111, 6), (0x1010101010101010, 3), (0xffff333300000000, 8), (0x88cc000088cc0000, 3), (0x3333330033333300, 7), (0xc000c00030003000, 3), (0xccff0000ccff, 7), (0xc0c0c0c000000000, 3), (0xc0ccc0ccc0ccc0cc, 6), (0xcc33, 4), (0xffff3333, 7), (0xc0c0c0c030303030, 6), (0xc000c0c0c0c0c0, 4), (0xf000f00000000000, 3), (0xc0f0c0f0c0f0c0f0, 6), (0x1155115511551155, 7), (0xc3c3c3c3c3c3c3c3, 8), (0xf030f030f030f030, 6), (0xcc330000cc33, 6), (0xbbbbbbbb00000000, 8), (0x441100004411, 4), (0x1133113311331133, 7), (0xf3f3f3f3, 7), (0xf0c0f0c0f0c0f0c0, 6), (0x5040504050405040, 4), (0xeeeeeeee00000000, 8)]

set_option maxRecDepth 20000 in
lemma table_ready : allFloors target floors := ⟨f_fcfcfcfc00000000_8, ⟨f_fcfcfcfc_8, ⟨f_ffff000033330000_8, ⟨f_eeee000000000000_6, ⟨f_55005555555555_8, ⟨f_f0f0f0f00f0f0f0f_9, ⟨f_f050f05000000000_6, ⟨f_ccccc0c000000000_6, ⟨f_5454545400000000_6, ⟨f_333300000033_6, ⟨f_f0f0ffff00000000_8, ⟨f_fffff0f000000000_8, ⟨f_f0fff0ff00000000_8, ⟨f_4444000000000000_3, ⟨f_f000f000_3, ⟨f_f5f5f5f5_7, ⟨f_ff0fff0f_6, ⟨f_3300003300_4, ⟨f_5050000000000000_3, ⟨f_5500ff005500ff_6, ⟨f_cc0ccc0c00000000_4, ⟨f_a0a0000000000000_3, ⟨f_d000d000d000d000_3, ⟨f_b000b000b000b000_3, ⟨f_ff33ff3300000000_7, ⟨f_f0a0f0a000000000_6, ⟨f_aaff000000000000_6, ⟨f_fcfc000000000000_6, ⟨f_f3f3f3f300000000_8, ⟨f_afaf000000000000_6, ⟨f_b0b0b0b000000000_6, ⟨f_3300003333_6, ⟨f_55000055550000_6, ⟨f_cccccc00_6, ⟨f_ff00ffff_7, ⟨f_ccccc0c0_6, ⟨f_1111_3, ⟨f_f000f0f0f0f0f0_7, ⟨f_f0f0ffff_7, ⟨f_f0f0f00000000000_6, ⟨f_4444_3, ⟨f_a0f0a0f000000000_6, ⟨f_50005050505050_5, ⟨f_44440000_3, ⟨f_ff00f000ff00f0_6, ⟨f_f0ff000000000000_6, ⟨f_f00000000f0000_3, ⟨f_cc0ccc0c_4, ⟨f_77007700000000_4, ⟨f_8888cccc_6, ⟨f_e0e0e0e000000000_6, ⟨f_d0d0d0d000000000_6, ⟨f_ff00ff0000ff00ff_8, ⟨f_3300000033_3, ⟨f_f300f300f300f3_6, ⟨f_ee000000ee_4, ⟨f_c3c3c3c3_6, ⟨f_5050000055550000_6, ⟨f_303000003333_6, ⟨f_f0f0f0f00000f0f0_8, ⟨f_5050505000005050_6, ⟨f_5050505055555555_8, ⟨f_ccccc0c0ccccc0c0_8, ⟨f_aaaaaaaa55555555_9, ⟨f_ffffff0000000000_8, ⟨f_333300001111_6, ⟨f_33330000333300_6, ⟨f_f000f0f0f000f0f0_7, ⟨f_ff000000000000_3, ⟨f_ffffff00000000_7, ⟨f_f00f0000_3, ⟨f_333300_4, ⟨f_33000000330000_3, ⟨f_303000003030_3, ⟨f_fcfc0000fcfc_7, ⟨f_333300003030_6, ⟨f_aaffaaff00000000_8, ⟨f_f5f50000f5f5_7, ⟨f_55000055_4, ⟨f_f0f0c0c000000000_6, ⟨f_f00000f0f00000_3, ⟨f_c0c0ccccc0c0cccc_7, ⟨f_f0f00f0ff0f00f0f_8, ⟨f_a0a05050a0a05050_6, ⟨f_666600006666_6, ⟨f_eeee0000eeee_7, ⟨f_5050555550505555_8, ⟨f_aaaaffff00000000_8, ⟨f_bbbb0000bbbb0000_7, ⟨f_ffffcccc00000000_8, ⟨f_3333111133331111_7, ⟨f_2222111122221111_6, ⟨f_1010101010101010_3, ⟨f_ffff333300000000_8, ⟨f_88cc000088cc0000_3, ⟨f_3333330033333300_7, ⟨f_c000c00030003000_3, ⟨f_ccff0000ccff_7, ⟨f_c0c0c0c000000000_3, ⟨f_c0ccc0ccc0ccc0cc_6, ⟨f_cc33_4, ⟨f_ffff3333_7, ⟨f_c0c0c0c030303030_6, ⟨f_c000c0c0c0c0c0_4, ⟨f_f000f00000000000_3, ⟨f_c0f0c0f0c0f0c0f0_6, ⟨f_1155115511551155_7, ⟨f_c3c3c3c3c3c3c3c3_8, ⟨f_f030f030f030f030_6, ⟨f_cc330000cc33_6, ⟨f_bbbbbbbb00000000_8, ⟨f_441100004411_4, ⟨f_1133113311331133_7, ⟨f_f3f3f3f3_7, ⟨f_f0c0f0c0f0c0f0c0_6, ⟨f_5040504050405040_4, ⟨f_eeeeeeee00000000_8, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma validPoints : ptsMaskOK true true 0xffffffffffffffff target 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) = true := by decide +kernel

lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := mem_floor target floors table_ready

def nodeState0 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 0, 0, 0, 0)

def successors0 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 9 nodeState0

def group0_0States := (successors0.drop 0).take 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffffffffffff target 9 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_0States [.cut 0 [], .cut 1 [], .cut 0 [], .cut 2 []] (by decide +kernel)

def nodeState1 : Position := ([0xff00ff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 16711935, 4294967295, 71777214294589695, 0)

def successors1 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState1

def group1_0States := (successors1.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffffffffffff target 8 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group1_0States [.cut 3 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 4 [], .cut 0 [], .cut 3 [], .cut 5 [], .cut 6 [], .cut 0 [], .cut 3 [], .cut 6 [], .cut 3 [], .cut 0 [], .cut 7 [], .cut 3 [], .cut 0 [], .cut 7 [], .cut 3 [], .cut 8 [], .cut 3 [], .cut 8 [], .cut 3 [], .cut 9 [], .cut 3 [], .cut 9 [], .cut 3 [], .cut 10 [], .cut 9 [], .cut 11 [], .cut 3 [], .cut 6 [], .cut 3 []] (by decide +kernel)

def group1_36States := (successors1.drop 36).take 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group1_36 : verifiedNodes 0xffffffffffffffff target 8 group1_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group1_36States [.cut 9 [], .cut 3 [], .cut 7 [], .cut 3 [], .cut 8 [], .cut 3 [], .cut 9 [], .cut 6 [], .cut 12 []] (by decide +kernel)

def nodeState2 : Position := ([0xff00ff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67555025218437360, 71777214294589695, 1085102592571150095, 2)

def successors2 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState2

def group2_0States := (successors2.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffffffffffff target 7 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group2_0States [.cut 3 [], .cut 13 [], .cut 6 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 13 [], .cut 14 [], .cut 15 [], .cut 6 [], .cut 16 [], .cut 14 [], .cut 13 [], .cut 14 [], .cut 17 [], .cut 9 [2082], .cut 13 [], .cut 18 [], .cut 17 [], .cut 14 [], .cut 18 [], .cut 18 [], .cut 14 [], .cut 19 [], .cut 6 [], .cut 14 [], .cut 13 [], .cut 14 [], .cut 17 [], .cut 20 [], .cut 17 [], .cut 14 [], .cut 13 [], .cut 20 [], .cut 21 [], .cut 14 []] (by decide +kernel)

def group2_36States := (successors2.drop 36).take 33

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group2_36 : verifiedNodes 0xffffffffffffffff target 7 group2_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group2_36States [.cut 13 [], .cut 18 [], .cut 13 [], .cut 14 [], .cut 21 [], .cut 21 [], .cut 6 [], .cut 18 [], .cut 14 [], .cut 14 [], .cut 9 [2082], .cut 14 [], .cut 20 [], .cut 21 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 21 [], .cut 21 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 6 [], .cut 20 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 18 [], .cut 21 [], .cut 18 [], .cut 22 [], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffffffffffff target 8 nodeState2 :=
  join_named (ps := (group2_0States ++ (group2_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group2_0 (verified_append group2_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group1_46States := (successors1.drop 46).take 23

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group1_46 : verifiedNodes 0xffffffffffffffff target 8 group1_46States :=
  verified_by_tree (by decide) validPoints floorAvailable group1_46States [.cut 6 [], .cut 7 [], .cut 9 [], .cut 24 [], .cut 7 [], .cut 25 [], .cut 8 [], .cut 8 [], .cut 26 [], .cut 27 [], .cut 28 [], .cut 9 [], .cut 6 [], .cut 0 [], .cut 7 [], .cut 6 [], .cut 8 [], .cut 8 [], .cut 29 [], .cut 3 [], .cut 8 [], .cut 8 [], .cut 30 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffffffffffff target 9 nodeState1 :=
  join_named (ps := (group1_0States ++ (group1_36States ++ ([nodeState2] ++ (group1_46States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_36 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_46 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))

def group0_5States := (successors0.drop 5).take 3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xffffffffffffffff target 9 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_5States [.cut 0 [], .cut 4 [], .cut 0 []] (by decide +kernel)

def nodeState3 : Position := ([0xffff0000ffff, 0xff00ff00000000, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 71777214277877760, 4294967295, 71777214294589695, 3)

def successors3 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState3

def group3_0States := (successors3.drop 0).take 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffffffffffffffff target 8 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group3_0States [.cut 15 [], .cut 31 [], .cut 32 [], .cut 15 [], .cut 33 [], .cut 31 [], .cut 32 [], .cut 34 [], .cut 35 []] (by decide +kernel)

def nodeState4 : Position := ([0xff00ff00000000, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0fffff0f0fffff, 0x3333333333333333, 0x5555555555555555], 1085367506154029055, 281470681808895, 1085102592571150095, 1)

def successors4 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState4

def group4_0States := (successors4.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffffffffffffffff target 7 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group4_0States [.cut 6 [], .cut 6 [], .cut 6 [], .cut 36 [], .cut 37 [], .cut 38 [], .cut 38 [], .cut 36 [], .cut 6 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 6 [], .cut 37 [], .cut 37 [], .cut 6 [], .cut 39 [], .cut 36 [], .cut 36 [], .cut 31 [], .cut 40 [], .cut 36 [], .cut 36 [], .cut 40 [], .cut 25 [], .cut 36 [], .cut 36 []] (by decide +kernel)

def group4_36States := (successors4.drop 36).take 28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group4_36 : verifiedNodes 0xffffffffffffffff target 7 group4_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group4_36States [.cut 41 [], .cut 35 [], .cut 31 [], .cut 31 [], .cut 40 [], .cut 31 [], .cut 36 [], .cut 36 [], .cut 37 [], .cut 40 [], .cut 6 [], .cut 36 [], .cut 36 [], .cut 42 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 31 [], .cut 36 [], .cut 36 [], .cut 31 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffffffffffffff target 8 nodeState4 :=
  join_named (ps := (group4_0States ++ (group4_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group4_0 (verified_append group4_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group3_10States := (successors3.drop 10).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group3_10 : verifiedNodes 0xffffffffffffffff target 8 group3_10States :=
  verified_by_tree (by decide) validPoints floorAvailable group3_10States [.cut 31 []] (by decide +kernel)

def nodeState5 : Position := ([0xf0f00000f0f0, 0xff00ff00000000, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 264913582878960, 281470681808895, 1085102592571150095, 2)

def successors5 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState5

def group5_0States := (successors5.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffffffffffffffff target 7 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group5_0States [.cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 32 [], .cut 43 [], .cut 32 [], .cut 31 [], .cut 38 [], .cut 31 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 43 [], .cut 37 [], .cut 35 [], .cut 35 [], .cut 43 [], .cut 6 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 []] (by decide +kernel)

def group5_36States := (successors5.drop 36).take 26

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group5_36 : verifiedNodes 0xffffffffffffffff target 7 group5_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group5_36States [.cut 6 [], .cut 44 [], .cut 37 [], .cut 6 [], .cut 43 [], .cut 31 [], .cut 31 [], .cut 43 [], .cut 25 [], .cut 43 [], .cut 43 [], .cut 26 [], .cut 43 [], .cut 37 [], .cut 31 [], .cut 6 [], .cut 35 [], .cut 43 [], .cut 6 [], .cut 43 [], .cut 43 [], .cut 42 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffffffffffffff target 8 nodeState5 :=
  join_named (ps := (group5_0States ++ (group5_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group5_0 (verified_append group5_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group3_12States := (successors3.drop 12).take 14

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group3_12 : verifiedNodes 0xffffffffffffffff target 8 group3_12States :=
  verified_by_tree (by decide) validPoints floorAvailable group3_12States [.cut 32 [], .cut 38 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 32 [], .cut 31 [], .cut 32 [], .cut 31 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 15 []] (by decide +kernel)

def nodeState6 : Position := ([0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 1152657617773858575, 71777214277877760, 1085102592571150095, 1)

def successors6 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState6

def group6_0States := (successors6.drop 0).take 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xffffffffffffffff target 7 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group6_0States [.cut 39 [], .cut 31 [2083], .cut 45 [], .cut 38 [], .cut 37 [], .cut 6 [], .cut 37 []] (by decide +kernel)

def nodeState7 : Position := ([0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xfff0fff0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67555025218437360, 71777214294589695, 1085102592571150095, 2)

def successors7 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 6 nodeState7

def group7_0States := (successors7.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffffffffffffff target 6 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group7_0States [.cut 14 [], .cut 31 [1058, 2116], .cut 46 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 42 [], .cut 14 [], .cut 41 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 25 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 41 []] (by decide +kernel)

def group7_36States := (successors7.drop 36).take 13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group7_36 : verifiedNodes 0xffffffffffffffff target 6 group7_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group7_36States [.cut 46 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 47 [], .cut 48 [], .cut 22 [], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffffffffffffff target 7 nodeState7 :=
  join_named (ps := (group7_0States ++ (group7_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group7_0 (verified_append group7_36 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group6_8States := (successors6.drop 8).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group6_8 : verifiedNodes 0xffffffffffffffff target 7 group6_8States :=
  verified_by_tree (by decide) validPoints floorAvailable group6_8States [.cut 37 [], .cut 6 [], .cut 0 [], .cut 37 [], .cut 37 [], .cut 3 [], .cut 6 [], .cut 6 [], .cut 49 [], .cut 31 [2083], .cut 31 [2083], .cut 49 [], .cut 25 [], .cut 42 [], .cut 6 [], .cut 41 [], .cut 15 [], .cut 15 [], .cut 15 [], .cut 6 [], .cut 37 [], .cut 31 [2083], .cut 6 [], .cut 37 [], .cut 49 [], .cut 6 [], .cut 42 [], .cut 6 [], .cut 42 [], .cut 49 [], .cut 31 [2083], .cut 31 [2083], .cut 49 [], .cut 25 [], .cut 42 [], .cut 6 []] (by decide +kernel)

def group6_44States := (successors6.drop 44).take 5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group6_44 : verifiedNodes 0xffffffffffffffff target 7 group6_44States :=
  verified_by_tree (by decide) validPoints floorAvailable group6_44States [.cut 41 [], .cut 50 [], .cut 42 [], .cut 51 [], .cut 31 [2083]] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffffffffffffff target 8 nodeState6 :=
  join_named (ps := (group6_0States ++ ([nodeState7] ++ (group6_8States ++ (group6_44States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group6_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group6_8 (verified_append group6_44 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group3_27States := (successors3.drop 27).take 13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group3_27 : verifiedNodes 0xffffffffffffffff target 8 group3_27States :=
  verified_by_tree (by decide) validPoints floorAvailable group3_27States [.cut 52 [], .cut 52 [], .cut 15 [], .cut 37 [], .cut 15 [], .cut 31 [], .cut 15 [], .cut 49 [], .cut 15 [], .cut 32 [], .cut 15 [], .cut 4 [], .cut 37 []] (by decide +kernel)

def nodeState8 : Position := ([0xffff0000ffff, 0xff00ff00000000, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def successors8 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState8

def group8_0States := (successors8.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffffffffffffffff target 7 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group8_0States [.cut 43 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 19 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 25 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 41 [], .cut 53 [], .cut 16 [], .cut 19 [], .cut 14 [], .cut 14 [], .cut 54 [], .cut 53 [], .cut 14 []] (by decide +kernel)

def group8_36States := (successors8.drop 36).take 26

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group8_36 : verifiedNodes 0xffffffffffffffff target 7 group8_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group8_36States [.cut 37 [], .cut 49 [1058], .cut 14 [], .cut 42 [], .cut 14 [], .cut 42 [], .cut 40 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 40 [], .cut 53 [], .cut 25 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 26 [], .cut 53 [], .cut 55 [], .cut 53 [], .cut 22 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffffffffffffff target 8 nodeState8 :=
  join_named (ps := (group8_0States ++ (group8_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group8_0 (verified_append group8_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def nodeState9 : Position := ([0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00000000, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67555025218437360, 71777214294589695, 1085102592571150095, 2)

def successors9 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState9

def group9_0States := (successors9.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffffffffffffffff target 7 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group9_0States [.cut 43 [], .cut 14 [], .cut 36 [], .cut 31 [1058], .cut 43 [], .cut 32 [1058], .cut 36 [], .cut 14 [], .cut 15 [], .cut 16 [], .cut 36 [], .cut 14 [], .cut 0 [], .cut 14 [], .cut 3 [], .cut 6 [], .cut 3 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 19 [], .cut 19 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 36 [], .cut 47 [], .cut 36 [], .cut 14 [], .cut 40 [], .cut 47 [], .cut 25 [], .cut 14 []] (by decide +kernel)

def group9_36States := (successors9.drop 36).take 33

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group9_36 : verifiedNodes 0xffffffffffffffff target 7 group9_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group9_36States [.cut 36 [], .cut 42 [], .cut 36 [], .cut 14 [], .cut 41 [], .cut 41 [], .cut 19 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 31 [1058], .cut 14 [], .cut 47 [], .cut 25 [], .cut 14 [], .cut 42 [], .cut 14 [], .cut 41 [], .cut 41 [], .cut 14 [], .cut 37 [], .cut 31 [1058], .cut 14 [], .cut 37 [], .cut 47 [], .cut 14 [], .cut 42 [], .cut 14 [], .cut 42 [], .cut 47 [], .cut 42 [], .cut 22 [], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffffffffffffff target 8 nodeState9 :=
  join_named (ps := (group9_0States ++ (group9_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group9_0 (verified_append group9_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group3_42States := (successors3.drop 42).take 13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group3_42 : verifiedNodes 0xffffffffffffffff target 8 group3_42States :=
  verified_by_tree (by decide) validPoints floorAvailable group3_42States [.cut 37 [], .cut 49 [], .cut 31 [], .cut 31 [], .cut 49 [], .cut 4 [], .cut 32 [], .cut 32 [], .cut 4 [], .cut 49 [], .split [.cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 31 [], .cut 36 [], .cut 36 [], .cut 31 [], .cut 56 [], .cut 31 [], .cut 31 [], .cut 6 [], .cut 36 [], .cut 36 [], .cut 42 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 []], .cut 31 [], .cut 31 []] (by decide +kernel)

def group3_55States := (successors3.drop 55).take 10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group3_55 : verifiedNodes 0xffffffffffffffff target 8 group3_55States :=
  verified_by_tree (by decide) validPoints floorAvailable group3_55States [.cut 1 [], .cut 49 [], .cut 37 [], .cut 32 [], .cut 15 [], .cut 4 [], .cut 49 [], .cut 31 [], .cut 49 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffffffffffffff target 9 nodeState3 :=
  join_named (ps := (group3_0States ++ ([nodeState4] ++ (group3_10States ++ ([nodeState5] ++ (group3_12States ++ ([nodeState6] ++ (group3_27States ++ ([nodeState8] ++ ([nodeState9] ++ (group3_42States ++ (group3_55States ++ [])))))))))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group3_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group3_10 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group3_12 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group3_27 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group3_42 (verified_append group3_55 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))))

def group0_9States := (successors0.drop 9).take 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_9 : verifiedNodes 0xffffffffffffffff target 9 group0_9States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_9States [.cut 1 [], .cut 0 []] (by decide +kernel)

def nodeState10 : Position := ([0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555], 1085102596613472255, 4294967295, 1085102592571150095, 1)

def successors10 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState10

def group10_0States := (successors10.drop 0).take 26

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffffffffffffffff target 8 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group10_0States [.cut 57 [], .cut 58 [], .cut 57 [], .cut 34 [], .cut 57 [], .cut 59 [], .cut 58 [], .cut 59 [], .cut 57 [], .cut 6 [], .cut 57 [], .cut 15 [], .cut 57 [], .cut 6 [], .cut 57 [], .cut 58 [], .cut 57 [], .cut 58 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 6 [], .cut 59 [], .cut 59 [], .cut 6 []] (by decide +kernel)

def nodeState11 : Position := ([0xffff0000ffff, 0xf000f00ff00ff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 4222189091881215, 71777214294589695, 1085102596613472255, 0)

def successors11 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState11

def group11_0States := (successors11.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffffffffffffffff target 7 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group11_0States [.cut 18 [], .cut 6 [], .cut 18 [], .cut 6 [], .cut 18 [], .cut 18 [], .cut 6 [], .cut 15 [], .cut 6 [], .cut 18 [], .cut 6 [], .cut 18 [], .cut 3 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 6 [], .cut 6 [], .cut 18 [], .cut 6 [], .cut 6 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 49 [], .cut 58 [67], .cut 58 [67], .cut 49 [], .cut 21 [], .cut 18 [], .cut 18 [], .cut 21 [], .cut 18 [], .cut 6 [], .cut 6 []] (by decide +kernel)

def group11_36States := (successors11.drop 36).take 11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group11_36 : verifiedNodes 0xffffffffffffffff target 7 group11_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group11_36States [.cut 18 [], .cut 6 [], .cut 6 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 21 [], .cut 18 [], .cut 18 [], .cut 21 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffffffffffffffff target 8 nodeState11 :=
  join_named (ps := (group11_0States ++ (group11_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group11_0 (verified_append group11_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group10_27States := (successors10.drop 27).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group10_27 : verifiedNodes 0xffffffffffffffff target 8 group10_27States :=
  verified_by_tree (by decide) validPoints floorAvailable group10_27States [.cut 6 [], .cut 15 [], .cut 52 [], .cut 15 [], .cut 6 [], .cut 49 [], .cut 58 [], .cut 58 [], .cut 49 [], .cut 25 [], .cut 57 [], .cut 57 [], .cut 41 [], .cut 0 [], .cut 0 [], .cut 6 [], .cut 6 [], .cut 59 [], .cut 58 [], .cut 6 [], .cut 1 [], .cut 49 [], .cut 6 [], .cut 57 [], .cut 57 [], .cut 60 [], .cut 6 [], .cut 15 [], .cut 6 [], .cut 15 [], .cut 6 [], .cut 57 [], .cut 57 [], .cut 15 [], .cut 50 [], .cut 57 []] (by decide +kernel)

def group10_63States := (successors10.drop 63).take 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group10_63 : verifiedNodes 0xffffffffffffffff target 8 group10_63States :=
  verified_by_tree (by decide) validPoints floorAvailable group10_63States [.cut 57 [], .cut 58 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffffffffffffff target 9 nodeState10 :=
  join_named (ps := (group10_0States ++ ([nodeState11] ++ (group10_27States ++ (group10_63States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group10_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group10_27 (verified_append group10_63 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))

def group0_12States := (successors0.drop 12).take 13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_12 : verifiedNodes 0xffffffffffffffff target 9 group0_12States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_12States [.cut 1 [], .cut 5 [], .cut 0 [], .cut 61 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 62 [], .cut 0 [], .cut 61 [], .cut 0 [], .cut 63 [], .cut 64 []] (by decide +kernel)

def nodeState12 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xffffff00ffffff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 72057589759737855, 281470681808895, 71777214294589695, 1)

def successors12 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState12

def group12_0States := (successors12.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xffffffffffffffff target 8 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group12_0States [.cut 0 [], .cut 3 [], .cut 65 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 4 [], .cut 15 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 57 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 65 [], .cut 36 [], .cut 2 [], .cut 57 [], .cut 36 [], .cut 36 [], .cut 66 [], .cut 36 [], .cut 66 [], .cut 36 [], .cut 36 [], .cut 2 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 65 []] (by decide +kernel)

def group12_36States := (successors12.drop 36).take 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group12_36 : verifiedNodes 0xffffffffffffffff target 8 group12_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group12_36States [.cut 36 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 67 [], .cut 19 []] (by decide +kernel)

def nodeState13 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xffffff00ffffff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67555025218437360, 71777214294589695, 1085102592571150095, 2)

def successors13 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState13

def group13_0States := (successors13.drop 0).take 26

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group13_0 : verifiedNodes 0xffffffffffffffff target 7 group13_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group13_0States [.cut 17 [], .cut 68 [], .cut 69 [1091], .cut 36 [], .cut 68 [], .cut 36 [], .cut 36 [], .split [.cut 14 [], .cut 14 [], .cut 46 [], .cut 18 [], .cut 18 [], .cut 46 [], .cut 18 [], .cut 70 [], .cut 49 [2082], .cut 42 []], .cut 71 [], .cut 72 [], .cut 14 [], .cut 53 [], .cut 72 [], .cut 36 [], .cut 53 [], .cut 14 [], .cut 73 [], .cut 73 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 53 [], .cut 53 [], .cut 40 [], .cut 53 [], .cut 53 []] (by decide +kernel)

def group13_26States := (successors13.drop 26).take 28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group13_26 : verifiedNodes 0xffffffffffffffff target 7 group13_26States :=
  verified_by_tree (by decide) validPoints floorAvailable group13_26States [.cut 40 [], .cut 21 [], .cut 36 [], .cut 36 [], .cut 21 [], .cut 45 [3170], .cut 53 [], .cut 73 [], .cut 21 [], .cut 21 [], .cut 14 [], .cut 65 [2082], .cut 67 [], .cut 14 [], .cut 47 [], .cut 65 [2082], .cut 65 [2082], .cut 47 [], .cut 41 [], .cut 65 [2082], .cut 21 [], .cut 18 [], .cut 60 [], .cut 65 [2082], .cut 18 [], .cut 21 [], .cut 65 [2082], .cut 74 [2115]] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xffffffffffffffff target 8 nodeState13 :=
  join_named (ps := (group13_0States ++ (group13_26States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group13_0 (verified_append group13_26 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group12_43States := (successors12.drop 43).take 5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group12_43 : verifiedNodes 0xffffffffffffffff target 8 group12_43States :=
  verified_by_tree (by decide) validPoints floorAvailable group12_43States [.cut 45 [], .cut 40 [], .cut 36 [], .cut 36 [], .cut 40 []] (by decide +kernel)

def nodeState14 : Position := ([0xffffffff, 0xffff0000ffff, 0x55005500550055, 0xff00ff00ff00ff, 0xffffff00ffffff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 23925738098196565, 71777214294589695, 6148914691236517205, 0)

def successors14 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState14

def group14_0States := (successors14.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group14_0 : verifiedNodes 0xffffffffffffffff target 7 group14_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group14_0States [.cut 68 [], .cut 36 [], .cut 68 [], .cut 36 [], .cut 71 [], .cut 72 [], .cut 14 [], .cut 53 [], .cut 72 [], .cut 36 [], .cut 53 [], .cut 14 [], .cut 36 [], .cut 36 [], .cut 43 [], .cut 43 [], .cut 36 [], .cut 73 [], .cut 21 [], .cut 21 [], .cut 73 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 14 [], .cut 36 [], .cut 21 [], .cut 14 [], .cut 36 []] (by decide +kernel)

def group14_36States := (successors14.drop 36).take 15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group14_36 : verifiedNodes 0xffffffffffffffff target 7 group14_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group14_36States [.cut 36 [], .cut 36 [], .cut 36 [], .cut 21 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 40 [], .cut 36 [], .cut 21 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xffffffffffffffff target 8 nodeState14 :=
  join_named (ps := (group14_0States ++ (group14_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group14_0 (verified_append group14_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group12_49States := (successors12.drop 49).take 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group12_49 : verifiedNodes 0xffffffffffffffff target 8 group12_49States :=
  verified_by_tree (by decide) validPoints floorAvailable group12_49States [.cut 36 [], .cut 36 [], .cut 26 [], .cut 6 [], .cut 65 [], .cut 65 [], .cut 36 []] (by decide +kernel)

def nodeState15 : Position := ([0xffffffff, 0xffff0000ffff, 0xf0f0f000f0f0f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67818908009165040, 72057589759737855, 1085102592571150095, 2)

def successors15 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState15

def group15_0States := (successors15.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group15_0 : verifiedNodes 0xffffffffffffffff target 7 group15_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group15_0States [.cut 3 [], .cut 13 [], .cut 75 [], .cut 18 [], .cut 36 [], .cut 73 [], .cut 13 [], .cut 73 [], .cut 15 [], .cut 36 [], .cut 58 [], .cut 36 [], .cut 57 [], .cut 43 [], .cut 67 [], .cut 73 [], .cut 36 [], .cut 73 [], .cut 43 [], .cut 73 [], .cut 36 [], .cut 65 [], .cut 73 [], .cut 6 [], .cut 67 [], .cut 57 [], .cut 73 [], .cut 43 [], .cut 18 [], .cut 18 [], .cut 73 [], .cut 36 [], .cut 36 [], .cut 73 [], .cut 40 [], .cut 73 []] (by decide +kernel)

def group15_36States := (successors15.drop 36).take 31

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group15_36 : verifiedNodes 0xffffffffffffffff target 7 group15_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group15_36States [.cut 36 [], .cut 73 [], .cut 36 [], .cut 73 [], .cut 40 [], .cut 73 [], .cut 21 [], .cut 21 [], .cut 36 [], .cut 73 [], .cut 36 [], .cut 36 [], .cut 21 [], .cut 73 [], .cut 73 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 73 [], .cut 36 [], .cut 73 [], .cut 74 [], .cut 73 [], .cut 73 [], .cut 36 [], .cut 73 [], .cut 18 [], .cut 36 [], .cut 73 [], .cut 36 [], .cut 73 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0xffffffffffffffff target 8 nodeState15 :=
  join_named (ps := (group15_0States ++ (group15_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group15_0 (verified_append group15_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group12_57States := (successors12.drop 57).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group12_57 : verifiedNodes 0xffffffffffffffff target 8 group12_57States :=
  verified_by_tree (by decide) validPoints floorAvailable group12_57States [.cut 65 [], .cut 6 [], .cut 36 [], .cut 7 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 7 [], .cut 36 [], .cut 76 [], .cut 65 [], .cut 76 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 61 [], .cut 65 [], .cut 57 [], .cut 36 [], .cut 26 [], .cut 36 [], .cut 40 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 74 [], .cut 40 [], .cut 77 [], .cut 36 [], .cut 36 [], .cut 29 [], .cut 36 [], .cut 36 [], .cut 36 []] (by decide +kernel)

def group12_93States := (successors12.drop 93).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group12_93 : verifiedNodes 0xffffffffffffffff target 8 group12_93States :=
  verified_by_tree (by decide) validPoints floorAvailable group12_93States [.cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffffffffffffffff target 9 nodeState12 :=
  join_named (ps := (group12_0States ++ (group12_36States ++ ([nodeState13] ++ (group12_43States ++ ([nodeState14] ++ (group12_49States ++ ([nodeState15] ++ (group12_57States ++ (group12_93States ++ [])))))))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group12_0 (verified_append group12_36 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group12_43 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append group12_49 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group12_57 (verified_append group12_93 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))

def group0_26States := (successors0.drop 26).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_26 : verifiedNodes 0xffffffffffffffff target 9 group0_26States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_26States [.cut 2 []] (by decide +kernel)

def nodeState16 : Position := ([0xffffffff, 0xffff0000ffff, 0xff000000ff0000, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 71776119077928960, 281470681808895, 71777214294589695, 3)

def successors16 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState16

def group16_0States := (successors16.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group16_0 : verifiedNodes 0xffffffffffffffff target 8 group16_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group16_0States [.cut 3 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 65 [], .cut 36 [], .cut 67 [], .cut 57 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 6 [], .cut 36 [], .cut 67 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 6 [], .cut 39 []] (by decide +kernel)

def group16_36States := (successors16.drop 36).take 24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group16_36 : verifiedNodes 0xffffffffffffffff target 8 group16_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group16_36States [.cut 7 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 7 [], .cut 36 [], .cut 25 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 26 [], .cut 36 [], .cut 39 [], .cut 67 [], .cut 67 [], .cut 39 [], .cut 40 [], .cut 36 [], .cut 36 [], .cut 40 []] (by decide +kernel)

def nodeState17 : Position := ([0xffffffff, 0xffff0000ffff, 0x55005500550055, 0xff000000ff0000, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 23925738098196565, 71777214294589695, 6148914691236517205, 0)

def successors17 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState17

def group17_0States := (successors17.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group17_0 : verifiedNodes 0xffffffffffffffff target 7 group17_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group17_0States [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 14 [], .cut 78 [], .cut 72 [], .cut 14 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 57 [], .cut 14 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 53 []] (by decide +kernel)

def group17_36States := (successors17.drop 36).take 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group17_36 : verifiedNodes 0xffffffffffffffff target 7 group17_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group17_36States [.cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound17 : excluded 0xffffffffffffffff target 8 nodeState17 :=
  join_named (ps := (group17_0States ++ (group17_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group17_0 (verified_append group17_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group16_61States := (successors16.drop 61).take 17

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group16_61 : verifiedNodes 0xffffffffffffffff target 8 group16_61States :=
  verified_by_tree (by decide) validPoints floorAvailable group16_61States [.cut 36 [], .cut 36 [], .cut 26 [], .cut 40 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 74 [], .cut 40 [], .cut 39 [], .cut 36 [], .cut 36 [], .cut 29 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound16 : excluded 0xffffffffffffffff target 9 nodeState16 :=
  join_named (ps := (group16_0States ++ (group16_36States ++ ([nodeState17] ++ (group16_61States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group16_0 (verified_append group16_36 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState17] from ⟨nodeBound17, True.intro⟩) (verified_append group16_61 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))

def group0_28States := (successors0.drop 28).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_28 : verifiedNodes 0xffffffffffffffff target 9 group0_28States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_28States [.cut 11 []] (by decide +kernel)

def nodeState18 : Position := ([0xffffffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0fffff0f0fffff, 0x3333333333333333, 0x5555555555555555], 1085367506154029055, 281470681808895, 1085102592571150095, 1)

def successors18 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState18

def group18_0States := (successors18.drop 0).take 11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group18_0 : verifiedNodes 0xffffffffffffffff target 8 group18_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group18_0States [.cut 6 [], .cut 65 [], .cut 6 [], .cut 38 [], .cut 6 [], .cut 59 [], .cut 59 [], .cut 6 [], .cut 39 [], .cut 65 [], .cut 65 []] (by decide +kernel)

def nodeState19 : Position := ([0xffffffff, 0xff00ff00ff00ff, 0xf00ff000f00ff00, 0xf0f0f0f0f0f0f0f, 0xf0fffff0f0fffff, 0x3333333333333333, 0x5555555555555555], 1081144286285725440, 71777214294589695, 1085367506154029055, 3)

def successors19 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState19

def group19_0States := (successors19.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group19_0 : verifiedNodes 0xffffffffffffffff target 7 group19_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group19_0States [.cut 18 [], .cut 53 [], .cut 38 [], .cut 36 [], .cut 18 [], .cut 36 [], .cut 6 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 18 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 18 [], .cut 53 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 53 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 53 [], .cut 40 [], .cut 53 []] (by decide +kernel)

def group19_36States := (successors19.drop 36).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group19_36 : verifiedNodes 0xffffffffffffffff target 7 group19_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group19_36States [.cut 65 [], .cut 18 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 79 [], .cut 18 [], .cut 40 [], .cut 53 [], .cut 18 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 40 [], .cut 18 [], .cut 53 [], .cut 53 [], .cut 18 [], .cut 40 [], .cut 18 [], .cut 36 [], .cut 36 [], .cut 18 [], .cut 53 [], .cut 66 [], .cut 53 [], .cut 18 [], .cut 53 []] (by decide +kernel)

def group19_72States := (successors19.drop 72).take 10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group19_72 : verifiedNodes 0xffffffffffffffff target 7 group19_72States :=
  verified_by_tree (by decide) validPoints floorAvailable group19_72States [.cut 53 [], .split [.cut 80 [], .cut 36 [], .cut 36 [], .cut 80 [], .cut 80 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 36 [], .cut 80 [], .cut 80 [], .cut 36 [], .cut 53 [], .cut 80 [], .cut 80 [], .cut 80 [], .cut 80 [], .cut 80 [], .cut 18 [], .cut 53 [], .cut 53 [], .cut 18 [], .cut 36 []], .cut 18 [], .cut 18 [], .cut 36 [], .cut 53 [], .cut 18 [], .cut 36 [], .cut 18 [], .cut 53 []] (by decide +kernel)

def group19_82States := (successors19.drop 82).take 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group19_82 : verifiedNodes 0xffffffffffffffff target 7 group19_82States :=
  verified_by_tree (by decide) validPoints floorAvailable group19_82States [.cut 36 [], .cut 53 [], .cut 36 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound19 : excluded 0xffffffffffffffff target 8 nodeState19 :=
  join_named (ps := (group19_0States ++ (group19_36States ++ (group19_72States ++ (group19_82States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group19_0 (verified_append group19_36 (verified_append group19_72 (verified_append group19_82 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group18_12States := (successors18.drop 12).take 25

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group18_12 : verifiedNodes 0xffffffffffffffff target 8 group18_12States :=
  verified_by_tree (by decide) validPoints floorAvailable group18_12States [.cut 81 [], .cut 65 [], .cut 65 [], .cut 81 [], .cut 25 [], .cut 60 [], .cut 6 [], .cut 41 [], .cut 11 [], .cut 82 [], .cut 82 [], .cut 6 [], .cut 59 [], .cut 65 [], .cut 6 [], .cut 59 [], .cut 81 [], .cut 6 [], .cut 60 [], .cut 6 [], .cut 60 [], .cut 79 [], .cut 65 [], .cut 65 [], .cut 65 []] (by decide +kernel)

def group18_37States := (successors18.drop 37).take 10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group18_37 : verifiedNodes 0xffffffffffffffff target 8 group18_37States :=
  verified_by_tree (by decide) validPoints floorAvailable group18_37States [.split [.cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 18 [], .cut 36 [], .cut 36 [], .cut 18 [], .cut 18 [], .cut 36 [], .cut 18 [], .cut 36 [], .cut 83 [], .cut 83 [], .cut 36 [], .cut 36 [], .cut 84 [], .cut 36 [], .cut 36 [], .cut 85 [], .cut 36 []], .cut 86 [], .cut 65 [], .cut 86 [], .cut 60 [], .cut 65 [], .cut 50 [], .cut 65 [], .cut 51 [], .cut 65 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound18 : excluded 0xffffffffffffffff target 9 nodeState18 :=
  join_named (ps := (group18_0States ++ ([nodeState19] ++ (group18_12States ++ (group18_37States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group18_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState19] from ⟨nodeBound19, True.intro⟩) (verified_append group18_12 (verified_append group18_37 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))

def nodeState20 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0fffff0f0fffff, 0x3333333333333333, 0x5555555555555555], 1085367506154029055, 281470681808895, 1085102592571150095, 1)

def successors20 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState20

def group20_0States := (successors20.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group20_0 : verifiedNodes 0xffffffffffffffff target 8 group20_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group20_0States [.cut 3 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 82 [], .cut 57 [], .cut 82 [], .cut 18 [], .cut 6 [], .cut 36 [], .cut 6 [], .cut 6 [], .cut 36 [], .cut 79 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 86 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 60 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 18 [], .cut 59 [], .cut 59 []] (by decide +kernel)

def group20_36States := (successors20.drop 36).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group20_36 : verifiedNodes 0xffffffffffffffff target 8 group20_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group20_36States [.cut 18 [], .cut 39 [], .cut 18 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 45 [], .cut 18 [], .cut 40 [], .cut 36 [], .cut 36 [], .cut 40 [], .cut 21 [], .cut 36 [], .cut 36 [], .cut 21 [], .cut 57 [], .cut 57 [], .cut 18 [], .cut 40 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 74 [], .cut 40 [], .cut 18 [], .cut 36 [], .cut 36 [], .cut 18 [], .cut 27 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 []] (by decide +kernel)

def group20_72States := (successors20.drop 72).take 18

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group20_72 : verifiedNodes 0xffffffffffffffff target 8 group20_72States :=
  verified_by_tree (by decide) validPoints floorAvailable group20_72States [.cut 7 [], .cut 36 [], .cut 87 [], .cut 65 [], .cut 86 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 61 [], .cut 65 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound20 : excluded 0xffffffffffffffff target 9 nodeState20 :=
  join_named (ps := (group20_0States ++ (group20_36States ++ (group20_72States ++ [])))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group20_0 (verified_append group20_36 (verified_append group20_72 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))

def nodeState21 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 264913582878960, 281470681808895, 1085102592571150095, 2)

def successors21 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState21

def group21_0States := (successors21.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group21_0 : verifiedNodes 0xffffffffffffffff target 8 group21_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group21_0States [.cut 57 [], .cut 3 [], .cut 3 [], .cut 57 [], .cut 57 [], .cut 82 [], .cut 57 [], .cut 67 [], .cut 82 [], .cut 86 [], .cut 82 [], .cut 57 [], .cut 82 [], .cut 57 [], .cut 7 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 6 [], .cut 59 [], .cut 59 [], .cut 6 [], .cut 7 [], .cut 62 [], .cut 62 [], .cut 7 [], .cut 25 [], .cut 57 [], .cut 57 [], .cut 26 [], .cut 27 [], .cut 59 [], .cut 62 [], .cut 6 [], .cut 62 []] (by decide +kernel)

def group21_36States := (successors21.drop 36).take 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group21_36 : verifiedNodes 0xffffffffffffffff target 8 group21_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group21_36States [.cut 7 [], .cut 6 [], .cut 57 [], .cut 57 [], .cut 60 [], .cut 3 [], .cut 57 [], .cut 57 [], .cut 88 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound21 : excluded 0xffffffffffffffff target 9 nodeState21 :=
  join_named (ps := (group21_0States ++ (group21_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group21_0 (verified_append group21_36 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))

def group0_32States := (successors0.drop 32).take 3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_32 : verifiedNodes 0xffffffffffffffff target 9 group0_32States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_32States [.cut 2 [], .cut 86 [], .cut 89 []] (by decide +kernel)

def nodeState22 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x3333ffff3333ffff, 0x5555555555555555], 3689573991287357439, 281470681808895, 3689348814741910323, 1)

def successors22 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState22

def group22_0States := (successors22.drop 0).take 26

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group22_0 : verifiedNodes 0xffffffffffffffff target 8 group22_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group22_0States [.cut 0 [], .cut 3 [], .cut 65 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 1 [], .cut 15 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 7 [], .cut 36 [], .cut 7 [], .cut 7 [], .cut 36 [], .cut 90 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 91 [], .cut 36 [], .cut 59 [1059]] (by decide +kernel)

def nodeState23 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x3333ffff3333ffff, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def successors23 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState23

def group23_0States := (successors23.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group23_0 : verifiedNodes 0xffffffffffffffff target 7 group23_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group23_0States [.cut 13 [], .cut 13 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 21 [], .cut 53 [], .cut 65 [2082], .cut 53 [], .cut 53 [], .cut 74 [1091], .cut 14 [], .cut 53 [], .cut 14 [], .cut 62 [1058]] (by decide +kernel)

def group23_36States := (successors23.drop 36).take 32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group23_36 : verifiedNodes 0xffffffffffffffff target 7 group23_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group23_36States [.cut 40 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 43 [], .cut 14 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 53 [], .cut 21 [], .cut 53 [], .cut 92 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 18 [], .cut 21 [], .cut 53 [], .cut 18 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound23 : excluded 0xffffffffffffffff target 8 nodeState23 :=
  join_named (ps := (group23_0States ++ (group23_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group23_0 (verified_append group23_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def nodeState24 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x3333ffff3333ffff, 0x5555555555555555], 67555025218437360, 71777214294589695, 1085102592571150095, 2)

def successors24 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState24

def group24_0States := (successors24.drop 0).take 19

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group24_0 : verifiedNodes 0xffffffffffffffff target 7 group24_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group24_0States [.cut 13 [], .cut 13 [], .cut 93 [2115], .cut 36 [], .cut 13 [], .cut 36 [], .cut 36 [], .split [.cut 36 [], .cut 43 [], .cut 13 [], .cut 18 [], .cut 31 [1058, 2116], .cut 14 [], .split [.cut 14 [], .cut 14 [], .cut 94 [], .cut 36 []], .cut 40 [], .cut 36 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 43 []], .cut 72 [], .cut 36 [], .cut 53 [], .cut 65 [2082], .cut 43 [], .cut 72 [], .cut 95 [2082], .cut 53 [], .cut 73 [], .cut 73 [], .cut 53 []] (by decide +kernel)

def group24_19States := (successors24.drop 19).take 32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group24_19 : verifiedNodes 0xffffffffffffffff target 7 group24_19States :=
  verified_by_tree (by decide) validPoints floorAvailable group24_19States [.cut 53 [], .cut 40 [], .cut 16 [1060], .cut 40 [], .cut 53 [], .cut 36 [], .cut 65 [2082], .cut 53 [], .cut 40 [], .cut 43 [], .cut 14 [], .cut 43 [], .cut 36 [], .cut 65 [2082], .cut 53 [], .cut 36 [], .cut 14 [], .cut 53 [], .cut 43 [], .split [.cut 14 [], .cut 96 [], .cut 53 [], .cut 18 []], .cut 43 [], .cut 21 [], .cut 92 [], .cut 92 [], .cut 21 [], .cut 53 [], .cut 73 [], .cut 97 [2115], .cut 65 [2082], .cut 14 [], .cut 65 [2082], .cut 14 []] (by decide +kernel)

def group24_51States := (successors24.drop 51).take 17

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group24_51 : verifiedNodes 0xffffffffffffffff target 7 group24_51States :=
  verified_by_tree (by decide) validPoints floorAvailable group24_51States [.cut 19 [], .cut 21 [], .cut 21 [], .cut 65 [2082], .cut 74 [2115], .cut 14 [], .cut 65 [2082], .cut 14 [], .cut 62 [2082], .cut 18 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 21 [], .cut 18 [], .cut 18 [], .cut 21 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound24 : excluded 0xffffffffffffffff target 8 nodeState24 :=
  join_named (ps := (group24_0States ++ (group24_19States ++ (group24_51States ++ [])))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group24_0 (verified_append group24_19 (verified_append group24_51 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group22_28States := (successors22.drop 28).take 13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group22_28 : verifiedNodes 0xffffffffffffffff target 8 group22_28States :=
  verified_by_tree (by decide) validPoints floorAvailable group22_28States [.cut 45 [], .cut 97 [], .cut 40 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 40 [], .cut 33 [], .cut 43 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 []] (by decide +kernel)

def nodeState25 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3300ff003300ff00, 0x3333333333333333, 0x5555555555555555], 3675217672255110912, 71777214294589695, 3689573991287357439, 3)

def successors25 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState25

def group25_0States := (successors25.drop 0).take 29

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group25_0 : verifiedNodes 0xffffffffffffffff target 7 group25_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group25_0States [.cut 43 [], .cut 53 [], .cut 15 [], .cut 36 [], .cut 43 [], .cut 68 [], .cut 3 [], .cut 43 [], .cut 43 [], .cut 68 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 []] (by decide +kernel)

def group25_29States := (successors25.drop 29).take 3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group25_29 : verifiedNodes 0xffffffffffffffff target 7 group25_29States :=
  verified_by_tree (by decide) validPoints floorAvailable group25_29States [.split [.cut 68 [], .cut 36 [], .cut 14 [], .cut 43 [], .cut 13 [], .cut 68 [], .cut 13 [], .cut 14 [], .cut 72 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 65 [2082], .cut 43 [], .cut 53 [], .cut 53 [], .cut 43 [], .cut 43 [], .cut 98 [], .cut 36 [], .cut 53 [], .cut 65 [2082], .cut 14 [], .cut 43 [], .cut 53 [], .cut 43 [], .cut 92 [], .cut 92 [], .cut 43 []], .cut 43 [], .cut 18 []] (by decide +kernel)

def group25_32States := (successors25.drop 32).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group25_32 : verifiedNodes 0xffffffffffffffff target 7 group25_32States :=
  verified_by_tree (by decide) validPoints floorAvailable group25_32States [.cut 43 [], .cut 43 [], .cut 53 [], .cut 40 [], .cut 65 [], .cut 53 [], .cut 53 [], .cut 43 [], .cut 40 [], .cut 43 [], .cut 36 [], .cut 36 [], .cut 43 [], .cut 40 [], .cut 53 [], .cut 57 [], .cut 43 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 40 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 43 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound25 : excluded 0xffffffffffffffff target 8 nodeState25 :=
  join_named (ps := (group25_0States ++ (group25_29States ++ (group25_32States ++ [])))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group25_0 (verified_append group25_29 (verified_append group25_32 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group22_42States := (successors22.drop 42).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group22_42 : verifiedNodes 0xffffffffffffffff target 8 group22_42States :=
  verified_by_tree (by decide) validPoints floorAvailable group22_42States [.cut 43 []] (by decide +kernel)

def nodeState26 : Position := ([0xffffffff, 0xffff0000ffff, 0x55005500550055, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x3333ffff3333ffff, 0x5555555555555555], 23925738098196565, 71777214294589695, 6148914691236517205, 0)

def successors26 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState26

def group26_0States := (successors26.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group26_0 : verifiedNodes 0xffffffffffffffff target 7 group26_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group26_0States [.cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 72 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 43 [], .cut 72 [], .cut 43 [], .cut 53 [], .cut 92 [], .cut 92 [], .cut 73 [], .cut 21 [], .cut 21 [], .cut 73 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 40 [], .cut 40 [], .cut 36 [], .cut 43 [], .cut 14 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 53 [], .cut 43 []] (by decide +kernel)

def group26_36States := (successors26.drop 36).take 28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group26_36 : verifiedNodes 0xffffffffffffffff target 7 group26_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group26_36States [.cut 43 [], .cut 36 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 92 [], .cut 92 [], .cut 53 [], .cut 36 [], .cut 40 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 43 [], .cut 36 [], .cut 21 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 21 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 36 [], .cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound26 : excluded 0xffffffffffffffff target 8 nodeState26 :=
  join_named (ps := (group26_0States ++ (group26_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group26_0 (verified_append group26_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group22_44States := (successors22.drop 44).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group22_44 : verifiedNodes 0xffffffffffffffff target 8 group22_44States :=
  verified_by_tree (by decide) validPoints floorAvailable group22_44States [.cut 36 [], .cut 36 [], .cut 26 [], .cut 40 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 74 [], .cut 40 [], .cut 27 [], .cut 43 [], .cut 65 [], .cut 36 [], .cut 6 [], .cut 36 [], .cut 62 [], .cut 43 [], .cut 77 [], .cut 36 [], .cut 36 [], .cut 29 [], .cut 57 [], .cut 57 [], .cut 36 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 57 [], .cut 36 []] (by decide +kernel)

def group22_80States := (successors22.drop 80).take 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group22_80 : verifiedNodes 0xffffffffffffffff target 8 group22_80States :=
  verified_by_tree (by decide) validPoints floorAvailable group22_80States [.cut 65 [], .cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound22 : excluded 0xffffffffffffffff target 9 nodeState22 :=
  join_named (ps := (group22_0States ++ ([nodeState23] ++ ([nodeState24] ++ (group22_28States ++ ([nodeState25] ++ (group22_42States ++ ([nodeState26] ++ (group22_44States ++ (group22_80States ++ [])))))))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group22_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState23] from ⟨nodeBound23, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState24] from ⟨nodeBound24, True.intro⟩) (verified_append group22_28 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState25] from ⟨nodeBound25, True.intro⟩) (verified_append group22_42 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState26] from ⟨nodeBound26, True.intro⟩) (verified_append group22_44 (verified_append group22_80 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))

def group0_36States := (successors0.drop 36).take 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_36 : verifiedNodes 0xffffffffffffffff target 9 group0_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_36States [.cut 93 [], .cut 62 [], .cut 2 [], .cut 61 [], .cut 61 [], .cut 87 [], .cut 59 []] (by decide +kernel)

def nodeState27 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def successors27 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState27

def group27_0States := (successors27.drop 0).take 10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group27_0 : verifiedNodes 0xffffffffffffffff target 8 group27_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group27_0States [.cut 0 [], .cut 3 [], .cut 12 [], .cut 6 [], .cut 15 [], .cut 19 [], .cut 3 [], .cut 6 [], .cut 4 [], .cut 15 []] (by decide +kernel)

def nodeState28 : Position := ([0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff00000000, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617521213440, 4294967295, 1152657617789587455, 3)

def successors28 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState28

def group28_0States := (successors28.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group28_0 : verifiedNodes 0xffffffffffffffff target 7 group28_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group28_0States [.cut 14 [], .cut 53 [], .cut 53 [], .cut 14 [], .cut 14 [], .cut 37 [], .cut 53 [], .cut 44 [], .cut 72 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 72 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 72 [], .cut 53 [], .cut 72 [], .cut 53 [], .cut 19 [], .cut 6 [], .cut 14 [], .cut 19 [], .cut 14 [], .cut 6 []] (by decide +kernel)

def group28_36States := (successors28.drop 36).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group28_36 : verifiedNodes 0xffffffffffffffff target 7 group28_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group28_36States [.cut 14 [], .cut 19 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 25 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 41 [], .cut 53 [], .cut 14 [], .cut 37 [], .cut 14 [], .cut 14 [], .cut 37 [], .cut 14 [], .cut 16 [], .cut 19 [], .cut 14 [], .cut 14 [], .cut 54 [], .cut 53 [], .cut 14 [], .cut 37 [], .cut 49 [1058], .cut 14 []] (by decide +kernel)

def group28_72States := (successors28.drop 72).take 35

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group28_72 : verifiedNodes 0xffffffffffffffff target 7 group28_72States :=
  verified_by_tree (by decide) validPoints floorAvailable group28_72States [.cut 42 [], .cut 14 [], .cut 42 [], .cut 3 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 68 [], .cut 14 [], .cut 68 [], .cut 14 [], .cut 68 [], .cut 40 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 40 [], .cut 53 [], .cut 25 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 41 [], .cut 53 [], .cut 55 [], .cut 53 [], .cut 22 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound28 : excluded 0xffffffffffffffff target 8 nodeState28 :=
  join_named (ps := (group28_0States ++ (group28_36States ++ (group28_72States ++ [])))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group28_0 (verified_append group28_36 (verified_append group28_72 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group27_11States := (successors27.drop 11).take 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group27_11 : verifiedNodes 0xffffffffffffffff target 8 group27_11States :=
  verified_by_tree (by decide) validPoints floorAvailable group27_11States [.cut 12 [], .cut 57 [], .cut 39 [], .cut 65 [], .cut 19 [], .cut 57 [], .cut 45 [], .cut 65 [], .cut 67 []] (by decide +kernel)

def nodeState29 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 67555025218437360, 71777214294589695, 1085102592571150095, 2)

def successors29 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState29

def group29_0States := (successors29.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group29_0 : verifiedNodes 0xffffffffffffffff target 7 group29_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group29_0States [.cut 16 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 72 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 57 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 60 [], .cut 14 [], .cut 41 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 25 [], .cut 14 [], .cut 53 [], .cut 14 []] (by decide +kernel)

def group29_36States := (successors29.drop 36).take 14

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group29_36 : verifiedNodes 0xffffffffffffffff target 7 group29_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group29_36States [.cut 41 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 47 [], .cut 53 [], .cut 47 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound29 : excluded 0xffffffffffffffff target 8 nodeState29 :=
  join_named (ps := (group29_0States ++ (group29_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group29_0 (verified_append group29_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group27_21States := (successors27.drop 21).take 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group27_21 : verifiedNodes 0xffffffffffffffff target 8 group27_21States :=
  verified_by_tree (by decide) validPoints floorAvailable group27_21States [.cut 59 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 62 [1058], .cut 19 []] (by decide +kernel)

def nodeState30 : Position := ([0xffffffff, 0xffff0000ffff, 0xcc00cc00cc00cc, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 57421771435671756, 71777214294589695, 3689348814741910323, 2)

def successors30 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState30

def group30_0States := (successors30.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group30_0 : verifiedNodes 0xffffffffffffffff target 7 group30_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group30_0States [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 53 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 99 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 21 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 53 [], .cut 14 []] (by decide +kernel)

def group30_36States := (successors30.drop 36).take 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group30_36 : verifiedNodes 0xffffffffffffffff target 7 group30_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group30_36States [.cut 100 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound30 : excluded 0xffffffffffffffff target 8 nodeState30 :=
  join_named (ps := (group30_0States ++ (group30_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group30_0 (verified_append group30_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group27_30States := (successors27.drop 30).take 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group27_30 : verifiedNodes 0xffffffffffffffff target 8 group27_30States :=
  verified_by_tree (by decide) validPoints floorAvailable group27_30States [.cut 19 [], .cut 25 [], .cut 25 [], .cut 60 [], .cut 6 [], .cut 41 [], .cut 41 [], .cut 59 []] (by decide +kernel)

def nodeState31 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 67555025218437360, 1085102592571150095, 1152657617789587455, 3)

def successors31 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState31

def group31_0States := (successors31.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group31_0 : verifiedNodes 0xffffffffffffffff target 7 group31_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group31_0States [.cut 16 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 72 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 57 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 60 [], .cut 14 [], .cut 41 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 47 [], .cut 53 [], .cut 47 []] (by decide +kernel)

def group31_36States := (successors31.drop 36).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group31_36 : verifiedNodes 0xffffffffffffffff target 7 group31_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group31_36States [.cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound31 : excluded 0xffffffffffffffff target 8 nodeState31 :=
  join_named (ps := (group31_0States ++ (group31_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group31_0 (verified_append group31_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group27_39States := (successors27.drop 39).take 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group27_39 : verifiedNodes 0xffffffffffffffff target 8 group27_39States :=
  verified_by_tree (by decide) validPoints floorAvailable group27_39States [.cut 59 [], .cut 6 [], .cut 59 [], .cut 59 [], .cut 6 [], .cut 59 [], .cut 62 [1058], .cut 6 [], .cut 60 [], .cut 6 [], .cut 60 [], .cut 7 [], .cut 62 [1058], .cut 65 [], .cut 19 [], .cut 65 []] (by decide +kernel)

def group27_55States := (successors27.drop 55).take 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group27_55 : verifiedNodes 0xffffffffffffffff target 8 group27_55States :=
  verified_by_tree (by decide) validPoints floorAvailable group27_55States [.split [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 53 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 21 [], .cut 19 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 []], .cut 7 [], .cut 19 [], .cut 25 []] (by decide +kernel)

def group27_59States := (successors27.drop 59).take 11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group27_59 : verifiedNodes 0xffffffffffffffff target 8 group27_59States :=
  verified_by_tree (by decide) validPoints floorAvailable group27_59States [.cut 25 [], .cut 57 [], .cut 60 [], .cut 57 [], .cut 6 [], .cut 26 [], .cut 41 [], .cut 50 [], .cut 60 [], .cut 51 [], .cut 30 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound27 : excluded 0xffffffffffffffff target 9 nodeState27 :=
  join_named (ps := (group27_0States ++ ([nodeState28] ++ (group27_11States ++ ([nodeState29] ++ (group27_21States ++ ([nodeState30] ++ (group27_30States ++ ([nodeState31] ++ (group27_39States ++ (group27_55States ++ (group27_59States ++ [])))))))))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group27_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState28] from ⟨nodeBound28, True.intro⟩) (verified_append group27_11 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState29] from ⟨nodeBound29, True.intro⟩) (verified_append group27_21 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState30] from ⟨nodeBound30, True.intro⟩) (verified_append group27_30 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState31] from ⟨nodeBound31, True.intro⟩) (verified_append group27_39 (verified_append group27_55 (verified_append group27_59 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))))

def nodeState32 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67555025218437360, 71777214294589695, 1085102592571150095, 2)

def successors32 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState32

def group32_0States := (successors32.drop 0).take 10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group32_0 : verifiedNodes 0xffffffffffffffff target 8 group32_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group32_0States [.cut 0 [], .cut 3 [], .cut 5 [3170], .cut 6 [], .cut 15 [], .cut 16 [], .cut 3 [], .cut 6 [], .cut 52 [], .cut 15 []] (by decide +kernel)

def nodeState33 : Position := ([0xffff0000ffff, 0xf000f000000000, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67555025202708480, 4294967295, 67555025218437360, 3)

def successors33 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState33

def group33_0States := (successors33.drop 0).take 23

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group33_0 : verifiedNodes 0xffffffffffffffff target 7 group33_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group33_0States [.cut 14 [], .cut 16 [], .cut 16 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 36 [], .cut 16 [], .cut 43 [], .cut 16 [], .cut 36 [], .cut 14 [], .cut 14 [], .split [.cut 46 [], .cut 18 [], .cut 18 [], .cut 46 [], .cut 18 [], .cut 70 [], .cut 49 [2082], .cut 42 []], .cut 2 [2115, 3077], .cut 14 [], .cut 14 [], .cut 37 [], .cut 37 [], .cut 37 [], .cut 37 [], .cut 14 [], .cut 47 []] (by decide +kernel)

def group33_23States := (successors33.drop 23).take 15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group33_23 : verifiedNodes 0xffffffffffffffff target 7 group33_23States :=
  verified_by_tree (by decide) validPoints floorAvailable group33_23States [.split [.cut 13 [], .cut 18 [], .cut 31 [1058, 2116], .cut 14 [], .split [.cut 14 [], .cut 14 [], .cut 94 [], .cut 36 []], .cut 40 [], .cut 36 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 43 []], .cut 101 [2115], .cut 47 [], .cut 2 [2115, 3077], .cut 42 [], .cut 42 [], .cut 49 [2082], .cut 3 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 14 []] (by decide +kernel)

def nodeState34 : Position := ([0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xfff0fff0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 1152657617773858575, 67555025202708480, 1085102592571150095, 1)

def successors34 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 6 nodeState34

def group34_0States := (successors34.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group34_0 : verifiedNodes 0xffffffffffffffff target 6 group34_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group34_0States [.cut 14 [], .cut 46 [], .cut 46 [], .cut 14 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 42 [], .cut 14 [], .cut 41 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 25 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 41 []] (by decide +kernel)

def group34_36States := (successors34.drop 36).take 13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group34_36 : verifiedNodes 0xffffffffffffffff target 6 group34_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group34_36States [.cut 46 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 14 [], .cut 46 [], .cut 47 [], .cut 48 [], .cut 22 [], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound34 : excluded 0xffffffffffffffff target 7 nodeState34 :=
  join_named (ps := (group34_0States ++ (group34_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group34_0 (verified_append group34_36 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group33_39States := (successors33.drop 39).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group33_39 : verifiedNodes 0xffffffffffffffff target 7 group33_39States :=
  verified_by_tree (by decide) validPoints floorAvailable group33_39States [.cut 16 [], .cut 37 [], .cut 14 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 42 [], .cut 14 [], .cut 41 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 16 [], .cut 37 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 36 [], .cut 47 [], .cut 36 [], .cut 14 [], .cut 40 [], .cut 47 [], .cut 25 [], .cut 14 [], .cut 36 [], .cut 42 [], .cut 36 [], .cut 14 [], .cut 41 [], .cut 41 [], .cut 6 [], .cut 14 [], .cut 16 []] (by decide +kernel)

def group33_75States := (successors33.drop 75).take 28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group33_75 : verifiedNodes 0xffffffffffffffff target 7 group33_75States :=
  verified_by_tree (by decide) validPoints floorAvailable group33_75States [.cut 14 [], .cut 37 [], .cut 6 [], .cut 14 [], .cut 14 [], .split [.cut 102 [], .cut 103 []], .cut 14 [], .cut 47 [], .cut 25 [], .cut 14 [], .cut 42 [], .cut 14 [], .cut 41 [], .cut 41 [], .cut 14 [], .cut 37 [], .cut 37 [], .cut 14 [], .cut 37 [], .cut 47 [], .cut 14 [], .cut 42 [], .cut 14 [], .cut 42 [], .cut 47 [], .cut 42 [], .cut 22 [], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound33 : excluded 0xffffffffffffffff target 8 nodeState33 :=
  join_named (ps := (group33_0States ++ (group33_23States ++ ([nodeState34] ++ (group33_39States ++ (group33_75States ++ [])))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group33_0 (verified_append group33_23 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState34] from ⟨nodeBound34, True.intro⟩) (verified_append group33_39 (verified_append group33_75 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group32_11States := (successors32.drop 11).take 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group32_11 : verifiedNodes 0xffffffffffffffff target 8 group32_11States :=
  verified_by_tree (by decide) validPoints floorAvailable group32_11States [.cut 16 [], .cut 57 [], .cut 39 [], .cut 65 []] (by decide +kernel)

def nodeState35 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xf0ffff00f0ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 67835465108094975, 281470681808895, 67555025218437360, 1)

def successors35 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState35

def group35_0States := (successors35.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group35_0 : verifiedNodes 0xffffffffffffffff target 7 group35_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group35_0States [.cut 6 [], .cut 104 [], .cut 65 [2082], .cut 14 [], .cut 104 [], .cut 16 [], .cut 14 [], .cut 65 [2082], .cut 18 [], .cut 36 [], .cut 53 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 65 [2082], .cut 67 [], .cut 65 [2082], .cut 65 [2082], .cut 2 [2115], .cut 65 [2082], .cut 43 [], .cut 18 [], .cut 18 [], .cut 73 [], .cut 73 [], .cut 53 [], .cut 53 [], .cut 40 [], .cut 53 [], .cut 53 [], .cut 40 [], .cut 21 [], .cut 36 [], .cut 36 []] (by decide +kernel)

def group35_36States := (successors35.drop 36).take 25

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group35_36 : verifiedNodes 0xffffffffffffffff target 7 group35_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group35_36States [.cut 21 [], .cut 14 [], .cut 65 [2082], .cut 18 [], .cut 14 [], .cut 14 [], .cut 65 [2082], .cut 67 [], .cut 14 [], .cut 47 [], .cut 65 [2082], .cut 65 [2082], .cut 47 [], .cut 21 [], .cut 18 [], .cut 18 [], .cut 21 [], .cut 73 [], .cut 53 [], .cut 70 [], .cut 70 [], .cut 21 [], .cut 21 [], .cut 65 [2082], .cut 74 [2115]] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound35 : excluded 0xffffffffffffffff target 8 nodeState35 :=
  join_named (ps := (group35_0States ++ (group35_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group35_0 (verified_append group35_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group32_16States := (successors32.drop 16).take 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group32_16 : verifiedNodes 0xffffffffffffffff target 8 group32_16States :=
  verified_by_tree (by decide) validPoints floorAvailable group32_16States [.cut 57 [], .cut 2 [2115], .cut 65 [], .cut 16 [], .cut 6 [], .cut 6 [], .cut 6 []] (by decide +kernel)

def nodeState36 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 67555025218437360, 1085102592571150095, 1)

def successors36 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState36

def group36_0States := (successors36.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group36_0 : verifiedNodes 0xffffffffffffffff target 7 group36_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group36_0States [.cut 19 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 19 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 53 [], .cut 14 [], .cut 57 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 60 [], .cut 14 [], .cut 41 [], .cut 6 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 25 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 41 [], .cut 53 [], .cut 14 []] (by decide +kernel)

def group36_36States := (successors36.drop 36).take 11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group36_36 : verifiedNodes 0xffffffffffffffff target 7 group36_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group36_36States [.cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 47 [], .cut 53 [], .cut 47 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound36 : excluded 0xffffffffffffffff target 8 nodeState36 :=
  join_named (ps := (group36_0States ++ (group36_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group36_0 (verified_append group36_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group32_24States := (successors32.drop 24).take 5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group32_24 : verifiedNodes 0xffffffffffffffff target 8 group32_24States :=
  verified_by_tree (by decide) validPoints floorAvailable group32_24States [.cut 12 [], .cut 59 [], .cut 7 [], .cut 16 [], .cut 65 []] (by decide +kernel)

def nodeState37 : Position := ([0xffffffff, 0xffff0000ffff, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x33f333f333f333f3, 0x5555555555555555], 3743392834916660211, 67555025218437360, 3689348814741910323, 1)

def successors37 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState37

def group37_0States := (successors37.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group37_0 : verifiedNodes 0xffffffffffffffff target 7 group37_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group37_0States [.cut 6 [], .cut 104 [], .cut 47 [], .cut 14 [], .cut 104 [], .cut 16 [], .cut 14 [], .cut 47 [], .cut 18 [], .cut 65 [2082], .cut 18 [], .cut 47 [], .cut 36 [], .cut 14 [], .cut 53 [], .cut 47 [], .cut 40 [], .cut 47 [], .cut 47 [], .cut 47 [], .cut 92 [], .cut 92 [], .cut 41 [1058], .cut 73 [], .cut 53 [], .cut 53 [], .cut 73 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 65 [2082], .cut 14 [], .cut 47 [], .cut 25 [1058], .cut 41 [1058], .cut 65 [2082]] (by decide +kernel)

def group37_36States := (successors37.drop 36).take 11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group37_36 : verifiedNodes 0xffffffffffffffff target 7 group37_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group37_36States [.cut 47 [], .cut 14 [], .cut 65 [2082], .cut 14 [], .cut 47 [], .cut 14 [], .cut 14 [], .cut 21 [], .cut 18 [], .cut 18 [], .cut 21 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound37 : excluded 0xffffffffffffffff target 8 nodeState37 :=
  join_named (ps := (group37_0States ++ (group37_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group37_0 (verified_append group37_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group32_30States := (successors32.drop 30).take 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group32_30 : verifiedNodes 0xffffffffffffffff target 8 group32_30States :=
  verified_by_tree (by decide) validPoints floorAvailable group32_30States [.cut 65 [], .cut 16 [], .cut 7 [], .cut 62 [2082], .cut 25 [], .cut 25 [], .cut 57 [], .cut 60 [], .cut 57 [], .cut 6 [], .cut 41 [], .cut 41 [], .cut 12 [3170], .cut 6 [], .cut 6 [], .cut 62 [2082]] (by decide +kernel)

def group32_46States := (successors32.drop 46).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group32_46 : verifiedNodes 0xffffffffffffffff target 8 group32_46States :=
  verified_by_tree (by decide) validPoints floorAvailable group32_46States [.split [.cut 6 [], .cut 104 [], .cut 65 [2082], .cut 14 [], .cut 104 [], .cut 16 [], .cut 14 [], .cut 65 [2082], .cut 18 [], .cut 65 [2082], .cut 18 [], .cut 65 [2082], .cut 105 [], .cut 105 [], .cut 65 [2082], .cut 14 [], .cut 47 [], .cut 47 [], .cut 47 [], .cut 25 [1058], .cut 41 [1058], .cut 65 [2082], .cut 62 [2082], .cut 14 [], .cut 65 [2082], .cut 14 [], .cut 47 [], .cut 14 [], .cut 14 [], .cut 21 [], .cut 18 [], .cut 18 [], .cut 21 []]] (by decide +kernel)

def nodeState38 : Position := ([0xffffffff, 0xffff0000ffff, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 57421771435671756, 71777214294589695, 3689348814741910323, 2)

def successors38 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState38

def group38_0States := (successors38.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group38_0 : verifiedNodes 0xffffffffffffffff target 7 group38_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group38_0States [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 65 [2082], .cut 18 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 27 [], .cut 14 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 65 [2082], .cut 14 [], .cut 18 [], .cut 14 [], .cut 21 []] (by decide +kernel)

def group38_36States := (successors38.drop 36).take 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group38_36 : verifiedNodes 0xffffffffffffffff target 7 group38_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group38_36States [.cut 14 [], .cut 47 [], .cut 14 [], .cut 41 [2082], .cut 14 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound38 : excluded 0xffffffffffffffff target 8 nodeState38 :=
  join_named (ps := (group38_0States ++ (group38_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group38_0 (verified_append group38_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group32_48States := (successors32.drop 48).take 21

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group32_48 : verifiedNodes 0xffffffffffffffff target 8 group32_48States :=
  verified_by_tree (by decide) validPoints floorAvailable group32_48States [.cut 62 [2082], .cut 25 [], .cut 25 [], .cut 60 [], .cut 6 [], .cut 41 [], .cut 41 [], .cut 6 [], .cut 59 [], .cut 59 [], .cut 6 [], .cut 59 [], .cut 62 [2082], .cut 6 [], .cut 60 [], .cut 6 [], .cut 60 [], .cut 50 [], .cut 60 [], .cut 51 [], .cut 30 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound32 : excluded 0xffffffffffffffff target 9 nodeState32 :=
  join_named (ps := (group32_0States ++ ([nodeState33] ++ (group32_11States ++ ([nodeState35] ++ (group32_16States ++ ([nodeState36] ++ (group32_24States ++ ([nodeState37] ++ (group32_30States ++ (group32_46States ++ ([nodeState38] ++ (group32_48States ++ []))))))))))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group32_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState33] from ⟨nodeBound33, True.intro⟩) (verified_append group32_11 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState35] from ⟨nodeBound35, True.intro⟩) (verified_append group32_16 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState36] from ⟨nodeBound36, True.intro⟩) (verified_append group32_24 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState37] from ⟨nodeBound37, True.intro⟩) (verified_append group32_30 (verified_append group32_46 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState38] from ⟨nodeBound38, True.intro⟩) (verified_append group32_48 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))))))

def group0_45States := (successors0.drop 45).take 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_45 : verifiedNodes 0xffffffffffffffff target 9 group0_45States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_45States [.cut 12 [], .cut 62 []] (by decide +kernel)

def nodeState39 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x33ff33ff33ff33ff, 0x5555555555555555], 3746770586177582079, 71777214294589695, 3689348814741910323, 1)

def successors39 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState39

def group39_0States := (successors39.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group39_0 : verifiedNodes 0xffffffffffffffff target 8 group39_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group39_0States [.cut 0 [], .cut 3 [], .cut 65 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 4 [], .cut 15 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 106 [], .cut 36 [], .cut 36 [], .cut 19 [], .cut 7 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 62 []] (by decide +kernel)

def group39_36States := (successors39.drop 36).take 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group39_36 : verifiedNodes 0xffffffffffffffff target 8 group39_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group39_36States [.cut 7 [], .cut 6 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 6 [], .cut 36 []] (by decide +kernel)

def nodeState40 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x30f030f030f030f0, 0x3333333333333333, 0x5555555555555555], 3526372316402430192, 1085102592571150095, 3746770586177582079, 3)

def successors40 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState40

def group40_0States := (successors40.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group40_0 : verifiedNodes 0xffffffffffffffff target 7 group40_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group40_0States [.cut 3 [], .cut 13 [], .cut 75 [], .cut 47 [], .cut 36 [], .cut 73 [], .cut 13 [], .cut 73 [], .cut 15 [], .cut 36 [], .cut 58 [], .cut 36 [], .cut 43 [], .cut 73 [], .cut 36 [], .cut 73 [], .cut 43 [], .cut 73 [], .cut 36 [], .cut 73 [], .cut 6 [], .cut 47 [], .cut 7 [], .cut 73 [], .cut 18 [], .cut 73 [], .cut 40 [], .cut 47 [], .cut 36 [], .cut 36 [], .cut 73 [], .cut 73 [], .cut 92 [], .cut 73 [], .cut 92 [], .cut 27 []] (by decide +kernel)

def group40_36States := (successors40.drop 36).take 22

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group40_36 : verifiedNodes 0xffffffffffffffff target 7 group40_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group40_36States [.cut 107 [2083], .cut 40 [], .cut 73 [], .cut 36 [], .cut 73 [], .cut 65 [], .cut 36 [], .cut 73 [], .cut 40 [], .cut 73 [], .cut 21 [], .cut 92 [], .cut 36 [], .cut 73 [], .cut 36 [], .cut 92 [], .cut 21 [], .cut 73 [], .cut 92 [], .cut 73 [], .cut 92 [], .cut 73 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound40 : excluded 0xffffffffffffffff target 8 nodeState40 :=
  join_named (ps := (group40_0States ++ (group40_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group40_0 (verified_append group40_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group39_44States := (successors39.drop 44).take 20

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group39_44 : verifiedNodes 0xffffffffffffffff target 8 group39_44States :=
  verified_by_tree (by decide) validPoints floorAvailable group39_44States [.cut 65 [], .cut 106 [], .cut 36 [], .cut 36 [], .cut 106 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 106 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 26 [], .cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound39 : excluded 0xffffffffffffffff target 9 nodeState39 :=
  join_named (ps := (group39_0States ++ (group39_36States ++ ([nodeState40] ++ (group39_44States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group39_0 (verified_append group39_36 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState40] from ⟨nodeBound40, True.intro⟩) (verified_append group39_44 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))

def nodeState41 : Position := ([0xffffffff, 0xffff0000ffff, 0xcc00cc00cc00cc, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 57421771435671756, 71777214294589695, 3689348814741910323, 2)

def successors41 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState41

def group41_0States := (successors41.drop 0).take 21

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group41_0 : verifiedNodes 0xffffffffffffffff target 8 group41_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group41_0States [.cut 3 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 6 [], .cut 36 []] (by decide +kernel)

def nodeState42 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfcf0fcf0fcf0fcf, 0x3333333333333333, 0x5555555555555555], 1139146612745899983, 57421771435671756, 1085102592571150095, 1)

def successors42 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState42

def group42_0States := (successors42.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group42_0 : verifiedNodes 0xffffffffffffffff target 7 group42_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group42_0States [.cut 13 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 13 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 36 [], .cut 73 [], .cut 43 [], .cut 73 [], .cut 36 [], .cut 14 [], .cut 108 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 7 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 14 [], .cut 65 [], .cut 73 [], .cut 14 [], .cut 109 [], .cut 7 [1058]] (by decide +kernel)

def group42_36States := (successors42.drop 36).take 20

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group42_36 : verifiedNodes 0xffffffffffffffff target 7 group42_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group42_36States [.cut 14 [], .cut 92 [], .cut 14 [], .cut 41 [2082], .cut 36 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 73 [], .cut 36 [], .cut 14 [], .cut 108 [], .cut 73 [], .cut 108 [], .cut 14 [], .cut 92 [], .cut 14 []] (by decide +kernel)

def group42_56States := (successors42.drop 56).take 19

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group42_56 : verifiedNodes 0xffffffffffffffff target 7 group42_56States :=
  verified_by_tree (by decide) validPoints floorAvailable group42_56States [.split [.cut 14 [], .cut 14 [], .cut 92 [], .cut 92 [], .cut 14 [], .cut 92 [], .cut 36 [], .cut 14 [], .cut 92 [], .cut 14 [], .cut 92 [], .cut 14 [], .cut 92 [], .cut 53 [], .cut 53 [], .cut 14 [], .cut 14 []], .cut 92 [], .cut 40 [], .cut 14 [], .cut 65 [], .cut 36 [], .cut 73 [], .cut 36 [], .cut 14 [], .cut 27 [], .cut 108 [], .cut 40 [], .cut 73 [], .cut 21 [], .cut 14 [], .cut 36 [], .cut 92 [], .cut 36 [], .cut 14 []] (by decide +kernel)

def group42_75States := (successors42.drop 75).take 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group42_75 : verifiedNodes 0xffffffffffffffff target 7 group42_75States :=
  verified_by_tree (by decide) validPoints floorAvailable group42_75States [.cut 21 [], .cut 92 [], .cut 92 [], .cut 73 [], .cut 92 [], .cut 73 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound42 : excluded 0xffffffffffffffff target 8 nodeState42 :=
  join_named (ps := (group42_0States ++ (group42_36States ++ (group42_56States ++ (group42_75States ++ []))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group42_0 (verified_append group42_36 (verified_append group42_56 (verified_append group42_75 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group41_22States := (successors41.drop 22).take 19

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group41_22 : verifiedNodes 0xffffffffffffffff target 8 group41_22States :=
  verified_by_tree (by decide) validPoints floorAvailable group41_22States [.cut 65 [], .cut 65 [], .cut 36 [], .cut 6 [], .cut 65 [], .cut 65 [], .cut 65 [], .cut 36 [], .cut 25 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 110 [], .cut 36 [], .cut 109 [], .cut 7 [], .cut 7 []] (by decide +kernel)

def nodeState43 : Position := ([0xffffffff, 0xffff0000ffff, 0x55005500550055, 0xcc00cc00cc00cc, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 23925738098196565, 71777214294589695, 6148914691236517205, 0)

def successors43 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState43

def group43_0States := (successors43.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group43_0 : verifiedNodes 0xffffffffffffffff target 7 group43_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group43_0States [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 53 [], .cut 72 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 57 [], .cut 14 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 111 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 53 []] (by decide +kernel)

def group43_36States := (successors43.drop 36).take 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group43_36 : verifiedNodes 0xffffffffffffffff target 7 group43_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group43_36States [.cut 14 [], .cut 92 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound43 : excluded 0xffffffffffffffff target 8 nodeState43 :=
  join_named (ps := (group43_0States ++ (group43_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group43_0 (verified_append group43_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group41_42States := (successors41.drop 42).take 12

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group41_42 : verifiedNodes 0xffffffffffffffff target 8 group41_42States :=
  verified_by_tree (by decide) validPoints floorAvailable group41_42States [.cut 36 [], .cut 36 [], .cut 112 [], .cut 7 [], .cut 65 [], .cut 36 [], .cut 36 [], .cut 62 [], .cut 7 [], .cut 108 [], .cut 36 [], .cut 36 []] (by decide +kernel)

def group41_54States := (successors41.drop 54).take 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group41_54 : verifiedNodes 0xffffffffffffffff target 8 group41_54States :=
  verified_by_tree (by decide) validPoints floorAvailable group41_54States [.split [.cut 104 [], .cut 14 [], .cut 92 [], .cut 14 [], .cut 72 [], .cut 53 [], .cut 72 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 92 [], .cut 18 [], .cut 92 [], .cut 92 [], .cut 36 [], .cut 14 [], .cut 92 [], .cut 21 [], .cut 92 [], .cut 92 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 92 [], .cut 92 [], .cut 92 [], .cut 53 [], .cut 92 [], .cut 53 [], .cut 14 [], .cut 14 []], .cut 36 [], .cut 36 [], .cut 36 []] (by decide +kernel)

def group41_58States := (successors41.drop 58).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group41_58 : verifiedNodes 0xffffffffffffffff target 8 group41_58States :=
  verified_by_tree (by decide) validPoints floorAvailable group41_58States [.cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound41 : excluded 0xffffffffffffffff target 9 nodeState41 :=
  join_named (ps := (group41_0States ++ ([nodeState42] ++ (group41_22States ++ ([nodeState43] ++ (group41_42States ++ (group41_54States ++ (group41_58States ++ [])))))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group41_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState42] from ⟨nodeBound42, True.intro⟩) (verified_append group41_22 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState43] from ⟨nodeBound43, True.intro⟩) (verified_append group41_42 (verified_append group41_54 (verified_append group41_58 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))

def group0_49States := (successors0.drop 49).take 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_49 : verifiedNodes 0xffffffffffffffff target 9 group0_49States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_49States [.cut 62 []] (by decide +kernel)

def nodeState44 : Position := ([0xffffffff, 0xffff0000ffff, 0x55005500550055, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 23925738098196565, 71777214294589695, 6148914691236517205, 0)

def successors44 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState44

def group44_0States := (successors44.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group44_0 : verifiedNodes 0xffffffffffffffff target 8 group44_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group44_0States [.cut 3 [], .cut 21 [], .cut 15 [], .cut 21 [], .cut 3 [], .cut 21 [], .cut 15 [], .cut 21 [], .cut 57 [], .cut 21 [], .cut 65 [], .cut 21 [], .cut 57 [], .cut 21 [], .cut 25 [], .cut 21 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 6 [], .cut 21 [], .cut 25 [], .cut 21 [], .cut 25 [], .cut 21 [], .cut 6 [], .cut 21 [], .cut 3 [], .cut 21 [], .cut 65 [], .cut 25 [], .cut 25 [], .cut 21 [], .cut 7 [], .cut 25 [], .cut 26 []] (by decide +kernel)

def group44_36States := (successors44.drop 36).take 25

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group44_36 : verifiedNodes 0xffffffffffffffff target 8 group44_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group44_36States [.cut 26 [], .cut 21 [], .cut 61 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 57 [], .cut 26 [], .cut 21 [], .cut 21 [], .cut 25 [], .cut 25 [], .cut 21 [], .cut 25 [], .cut 25 [], .cut 21 [], .cut 25 [], .cut 21 [], .cut 21 [], .cut 25 [], .cut 21 [], .cut 21 [], .cut 57 [], .cut 57 [], .cut 21 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound44 : excluded 0xffffffffffffffff target 9 nodeState44 :=
  join_named (ps := (group44_0States ++ (group44_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group44_0 (verified_append group44_36 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))

def group0_51States := (successors0.drop 51).take 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_51 : verifiedNodes 0xffffffffffffffff target 9 group0_51States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_51States [.cut 61 [], .cut 61 [], .cut 76 [], .cut 0 []] (by decide +kernel)

def nodeState45 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3f3f3f3f3f3f3f3f, 0x5555555555555555], 4557430888798830399, 1085102592571150095, 3689348814741910323, 1)

def successors45 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState45

def group45_0States := (successors45.drop 0).take 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group45_0 : verifiedNodes 0xffffffffffffffff target 8 group45_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group45_0States [.cut 6 [], .cut 65 [], .cut 6 [], .cut 113 [], .cut 79 [], .cut 65 [], .cut 65 [], .cut 65 []] (by decide +kernel)

def nodeState46 : Position := ([0xffffffff, 0xffff0000ffff, 0x3f003f003f003f, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3f3f3f3f3f3f3f3f, 0x5555555555555555], 17733194119839807, 71777214294589695, 4557430888798830399, 0)

def successors46 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState46

def group46_0States := (successors46.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group46_0 : verifiedNodes 0xffffffffffffffff target 7 group46_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group46_0States [.cut 18 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 66 [], .cut 36 [], .cut 66 [], .cut 53 [], .cut 39 [], .cut 18 [], .cut 114 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 36 [], .cut 36 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 114 [], .cut 14 [], .cut 7 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 105 [], .cut 65 [], .cut 53 [], .cut 21 [], .cut 14 []] (by decide +kernel)

def group46_36States := (successors46.drop 36).take 28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group46_36 : verifiedNodes 0xffffffffffffffff target 7 group46_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group46_36States [.cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 21 [], .cut 53 [], .cut 65 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 105 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 114 [], .cut 65 [], .cut 98 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 115 [], .cut 98 [], .cut 53 [], .cut 98 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound46 : excluded 0xffffffffffffffff target 8 nodeState46 :=
  join_named (ps := (group46_0States ++ (group46_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group46_0 (verified_append group46_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group45_9States := (successors45.drop 9).take 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group45_9 : verifiedNodes 0xffffffffffffffff target 8 group45_9States :=
  verified_by_tree (by decide) validPoints floorAvailable group45_9States [.cut 65 [], .cut 65 []] (by decide +kernel)

def nodeState47 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3f003f003f003f00, 0x3f3f3f3f3f3f3f3f, 0x5555555555555555], 4539697694678990592, 71777214294589695, 4557430888798830399, 3)

def successors47 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState47

def group47_0States := (successors47.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group47_0 : verifiedNodes 0xffffffffffffffff target 7 group47_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group47_0States [.cut 18 [], .cut 53 [], .cut 31 [], .cut 36 [], .cut 31 [], .cut 98 [], .cut 6 [], .cut 18 [], .cut 105 [], .cut 98 [], .cut 36 [], .cut 53 [], .cut 18 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 18 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 25 [3106], .cut 53 [], .cut 36 [], .cut 53 [], .cut 18 [], .cut 53 [], .cut 105 [], .cut 98 [], .cut 18 [], .cut 98 [], .cut 7 [], .cut 53 [], .cut 105 []] (by decide +kernel)

def group47_36States := (successors47.drop 36).take 21

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group47_36 : verifiedNodes 0xffffffffffffffff target 7 group47_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group47_36States [.cut 65 [], .cut 98 [], .cut 98 [], .cut 36 [], .cut 98 [], .cut 60 [3073], .cut 105 [], .cut 65 [], .cut 53 [], .cut 21 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 21 [], .cut 105 [], .cut 98 [], .cut 53 [], .cut 98 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound47 : excluded 0xffffffffffffffff target 8 nodeState47 :=
  join_named (ps := (group47_0States ++ (group47_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group47_0 (verified_append group47_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group45_12States := (successors45.drop 12).take 11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group45_12 : verifiedNodes 0xffffffffffffffff target 8 group45_12States :=
  verified_by_tree (by decide) validPoints floorAvailable group45_12States [.cut 0 [], .cut 107 [], .cut 107 [], .cut 6 [], .cut 60 [], .cut 6 [], .cut 60 [], .cut 50 [], .cut 65 [], .cut 51 [], .cut 65 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound45 : excluded 0xffffffffffffffff target 9 nodeState45 :=
  join_named (ps := (group45_0States ++ ([nodeState46] ++ (group45_9States ++ ([nodeState47] ++ (group45_12States ++ [])))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group45_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState46] from ⟨nodeBound46, True.intro⟩) (verified_append group45_9 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState47] from ⟨nodeBound47, True.intro⟩) (verified_append group45_12 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))

def nodeState48 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x3f3f3f3f3f3f3f3f, 0x5555555555555555], 4557430888798830399, 1085102592571150095, 3689348814741910323, 1)

def successors48 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState48

def group48_0States := (successors48.drop 0).take 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group48_0 : verifiedNodes 0xffffffffffffffff target 8 group48_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group48_0States [.cut 3 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 3 [], .cut 36 [], .cut 15 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 []] (by decide +kernel)

def nodeState49 : Position := ([0xffffffff, 0xffff0000ffff, 0x3f003f003f003f, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 17733194119839807, 71777214294589695, 4557430888798830399, 0)

def successors49 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState49

def group49_0States := (successors49.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group49_0 : verifiedNodes 0xffffffffffffffff target 7 group49_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group49_0States [.cut 13 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 13 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 66 [], .cut 36 [], .cut 66 [], .cut 53 [], .cut 57 [], .cut 43 [], .cut 114 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 36 [], .cut 36 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 7 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 40 [], .cut 14 [], .cut 6 [], .cut 65 [], .cut 36 []] (by decide +kernel)

def group49_36States := (successors49.drop 36).take 32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group49_36 : verifiedNodes 0xffffffffffffffff target 7 group49_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group49_36States [.cut 53 [], .cut 36 [], .cut 14 [], .cut 109 [], .cut 40 [], .cut 53 [], .cut 21 [], .cut 14 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 14 [], .cut 21 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 53 [], .cut 14 [], .cut 65 [], .cut 53 [], .cut 14 [], .cut 114 [], .cut 98 [], .cut 14 [], .cut 36 [], .cut 14 [], .cut 115 [], .cut 98 [], .cut 53 [], .cut 98 [], .cut 53 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound49 : excluded 0xffffffffffffffff target 8 nodeState49 :=
  join_named (ps := (group49_0States ++ (group49_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group49_0 (verified_append group49_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group48_17States := (successors48.drop 17).take 5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group48_17 : verifiedNodes 0xffffffffffffffff target 8 group48_17States :=
  verified_by_tree (by decide) validPoints floorAvailable group48_17States [.cut 65 [], .cut 65 [], .cut 36 [], .cut 65 [], .cut 36 []] (by decide +kernel)

def nodeState50 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x3f003f003f003f00, 0x5555555555555555], 4539697694678990592, 71777214294589695, 4557430888798830399, 3)

def successors50 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 7 nodeState50

def group50_0States := (successors50.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group50_0 : verifiedNodes 0xffffffffffffffff target 7 group50_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group50_0States [.cut 13 [], .cut 53 [], .cut 15 [], .cut 36 [], .cut 31 [], .cut 68 [], .cut 3 [], .cut 13 [], .cut 105 [], .cut 68 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 43 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 25 [3106], .cut 53 [], .cut 36 [], .cut 53 [], .cut 98 [], .cut 65 [], .cut 53 [], .cut 53 [], .cut 105 [], .cut 98 [], .cut 18 [], .cut 53 [], .cut 7 []] (by decide +kernel)

def group50_36States := (successors50.drop 36).take 32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group50_36 : verifiedNodes 0xffffffffffffffff target 7 group50_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group50_36States [.cut 98 [], .cut 18 [], .cut 98 [], .cut 40 [], .cut 53 [], .cut 98 [], .cut 36 [], .cut 98 [], .cut 60 [3073], .cut 40 [], .cut 53 [], .cut 6 [], .cut 36 [], .cut 65 [], .cut 53 [], .cut 40 [], .cut 105 [], .cut 53 [], .cut 36 [], .cut 53 [], .cut 98 [], .cut 53 [], .cut 98 [], .cut 53 [], .cut 21 [], .cut 53 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 53 [], .cut 21 [], .cut 105 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound50 : excluded 0xffffffffffffffff target 8 nodeState50 :=
  join_named (ps := (group50_0States ++ (group50_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group50_0 (verified_append group50_36 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group48_23States := (successors48.drop 23).take 33

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group48_23 : verifiedNodes 0xffffffffffffffff target 8 group48_23States :=
  verified_by_tree (by decide) validPoints floorAvailable group48_23States [.cut 65 [], .cut 6 [], .cut 36 [], .cut 107 [], .cut 107 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 6 [], .cut 36 [], .cut 36 [], .cut 60 [], .cut 6 [], .cut 6 [], .cut 36 [], .cut 50 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 51 [], .cut 36 [], .cut 65 [], .cut 36 [], .cut 50 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 57 [], .cut 36 [], .cut 65 [], .cut 36 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound48 : excluded 0xffffffffffffffff target 9 nodeState48 :=
  join_named (ps := (group48_0States ++ ([nodeState49] ++ (group48_17States ++ ([nodeState50] ++ (group48_23States ++ [])))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group48_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState49] from ⟨nodeBound49, True.intro⟩) (verified_append group48_17 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState50] from ⟨nodeBound50, True.intro⟩) (verified_append group48_23 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))

def group0_57States := (successors0.drop 57).take 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_57 : verifiedNodes 0xffffffffffffffff target 9 group0_57States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_57States [.cut 28 [], .split [.cut 27 [], .cut 7 [], .cut 27 [], .cut 7 [], .cut 27 [], .cut 74 [], .cut 27 [], .cut 7 [], .cut 7 [], .cut 107 [], .cut 107 [], .cut 7 [], .cut 28 [], .cut 107 [], .cut 107 [], .cut 6 [], .cut 8 [], .cut 8 [], .cut 60 [], .cut 7 [], .cut 8 [], .cut 8 [], .cut 30 []], .cut 62 [], .cut 59 [], .cut 61 [], .cut 61 []] (by decide +kernel)

def nodeState51 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def successors51 := nextPositions 0xffffffffffffffff 0x3fcaaf8a3ffaaffa (points 0xc0355075c0055005) 8 nodeState51

def group51_0States := (successors51.drop 0).take 36

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group51_0 : verifiedNodes 0xffffffffffffffff target 8 group51_0States :=
  verified_by_tree (by decide) validPoints floorAvailable group51_0States [.cut 3 [], .cut 18 [], .cut 57 [], .cut 18 [], .cut 3 [], .cut 18 [], .cut 15 [], .cut 18 [], .cut 57 [], .cut 18 [], .cut 65 [], .cut 18 [], .cut 57 [], .cut 18 [], .cut 65 [], .cut 18 [], .cut 25 [], .cut 21 [], .cut 60 [], .cut 18 [], .cut 6 [], .cut 18 [], .cut 26 [], .cut 21 [], .cut 57 [], .cut 57 [], .cut 18 [], .cut 3 [], .cut 21 [], .cut 65 [], .cut 18 [], .cut 8 [], .cut 18 [], .cut 65 [], .cut 21 [], .cut 21 []] (by decide +kernel)

def group51_36States := (successors51.drop 36).take 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group51_36 : verifiedNodes 0xffffffffffffffff target 8 group51_36States :=
  verified_by_tree (by decide) validPoints floorAvailable group51_36States [.cut 18 [], .cut 18 [], .cut 21 [], .cut 6 [], .cut 6 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound51 : excluded 0xffffffffffffffff target 9 nodeState51 :=
  join_named (ps := (group51_0States ++ (group51_36States ++ []))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group51_0 (verified_append group51_36 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))

def group0_64States := (successors0.drop 64).take 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma group0_64 : verifiedNodes 0xffffffffffffffff target 9 group0_64States :=
  verified_by_tree (by decide) validPoints floorAvailable group0_64States [.cut 116 [], .cut 61 [], .cut 61 [], .cut 110 []] (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffffffffffff target 10 nodeState0 :=
  join_named (ps := (group0_0States ++ ([nodeState1] ++ (group0_5States ++ ([nodeState3] ++ (group0_9States ++ ([nodeState10] ++ (group0_12States ++ ([nodeState12] ++ (group0_26States ++ ([nodeState16] ++ (group0_28States ++ ([nodeState18] ++ ([nodeState20] ++ ([nodeState21] ++ (group0_32States ++ ([nodeState22] ++ (group0_36States ++ ([nodeState27] ++ ([nodeState32] ++ (group0_45States ++ ([nodeState39] ++ ([nodeState41] ++ (group0_49States ++ ([nodeState44] ++ (group0_51States ++ ([nodeState45] ++ ([nodeState48] ++ (group0_57States ++ ([nodeState51] ++ (group0_64States ++ []))))))))))))))))))))))))))))))) (by decide) validPoints (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group0_9 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group0_12 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group0_26 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState16] from ⟨nodeBound16, True.intro⟩) (verified_append group0_28 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState18] from ⟨nodeBound18, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState20] from ⟨nodeBound20, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState21] from ⟨nodeBound21, True.intro⟩) (verified_append group0_32 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState22] from ⟨nodeBound22, True.intro⟩) (verified_append group0_36 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState27] from ⟨nodeBound27, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState32] from ⟨nodeBound32, True.intro⟩) (verified_append group0_45 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState39] from ⟨nodeBound39, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState41] from ⟨nodeBound41, True.intro⟩) (verified_append group0_49 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState44] from ⟨nodeBound44, True.intro⟩) (verified_append group0_51 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState45] from ⟨nodeBound45, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState48] from ⟨nodeBound48, True.intro⟩) (verified_append group0_57 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState51] from ⟨nodeBound51, True.intro⟩) (verified_append group0_64 (show verifiedNodes 0xffffffffffffffff target 9 [] from True.intro)))))))))))))))))))))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffffffffffff target 11 :=
  root_lower target 0x3fcaaf8a3ffaaffa 10 (points 0xc0355075c0055005) [0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555] true
    (by decide +kernel) (by decide +kernel) nodeBound0

lemma gate_lower (s : Nat) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) s) : 13 ≤ s := by
  obtain ⟨C, legal, size, computes⟩ := hs
  have negs := markov2_of_chain (tab := target) (p0 := 1) (p1 := 37) (p2 := 39) (p3 := 63) legal computes
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have bins := lowU_to_circ_lb result (by decide) C legal (fun h => by cases h) computes
  have part := countP_split C.gates
  change C.gates.length ≤ s at size
  omega

end SixInputBounds

namespace CircuitTable127248

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  (4596679377998753786 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [17, 16]⟩,
    ⟨.and, [18, 11]⟩], 19⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 14 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end CircuitTable127248

open PEqualNP.MetaComplexity in
/-- The ordinary six-input truth table has a 14-gate realization and needs at least 13 gates. -/
theorem gateBounds :
    HasCircuitSize 6 (fun x => (4596679377998753786 : Nat).testBit (tableIndex x)) 14 ∧
    ∀ k, HasCircuitSize 6 (fun x => (4596679377998753786 : Nat).testBit (tableIndex x)) k → 13 ≤ k :=
  ⟨CircuitTable127248.upper, SixInputBounds.gate_lower⟩

end PEqualNP.Methods.SixInput127248
