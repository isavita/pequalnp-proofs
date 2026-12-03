import SynthesisBounds

namespace TableRestriction

open SynthesisBounds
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
