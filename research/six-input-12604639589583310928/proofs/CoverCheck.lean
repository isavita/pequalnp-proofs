import BranchRules

namespace TableRestriction
open SynthesisBounds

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
