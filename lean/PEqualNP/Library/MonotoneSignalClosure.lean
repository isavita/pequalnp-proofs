import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.MonotoneSignalClosure

/-- Words produced using previous signals, constant false, OR and AND. Each
bit position describes one input to the original circuit. -/
inductive Reach (history : List Nat) : Nat → Prop where
  | zero : Reach history 0
  | prev {v} : v ∈ history → Reach history v
  | join {u v} : Reach history u → Reach history v → Reach history (u ||| v)
  | meet {u v} : Reach history u → Reach history v → Reach history (u &&& v)

private def bit (hi : Option Nat) (i : Nat) : Bool :=
  match hi with
  | none => true
  | some h => h.testBit i

private def joinHi : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a ||| b)
  | _, _ => none

private def meetHi : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (a &&& b)

private def Known (h : List Nat) : Option Nat → Prop
  | none => True
  | some v => Reach h v

private theorem known_join {h : List Nat} {a b : Option Nat} (ha : Known h a) (hb : Known h b) :
    Known h (joinHi a b) := by
  cases a <;> cases b <;> first | trivial | exact Reach.join ha hb

private theorem known_meet {h : List Nat} {a b : Option Nat} (ha : Known h a) (hb : Known h b) :
    Known h (meetHi a b) := by
  cases a with
  | none => exact hb
  | some a => cases b with
              | none => exact ha
              | some b => exact Reach.meet ha hb

private theorem bit_join (a b : Option Nat) (i : Nat) :
    bit (joinHi a b) i = (bit a i || bit b i) := by
  cases a <;> cases b <;> simp [bit, joinHi, Nat.testBit_or]

private theorem bit_meet (a b : Option Nat) (i : Nat) :
    bit (meetHi a b) i = (bit a i && bit b i) := by
  cases a <;> cases b <;> simp [bit, meetHi, Nat.testBit_and]

private theorem split_input {hist : List Nat} {x z : Nat} (hz : Reach (x :: hist) z) :
    ∃ lo hi, Reach hist lo ∧ Known hist hi ∧
      (∀ i, lo.testBit i = true → bit hi i = true) ∧
      ∀ i, z.testBit i = if x.testBit i then bit hi i else lo.testBit i := by
  induction hz with
  | zero => exact ⟨0, some 0, .zero, Reach.zero, fun _ h => h, by simp [bit]⟩
  | @prev v hv =>
    rcases List.mem_cons.mp hv with rfl | old
    · refine ⟨0, none, .zero, trivial, by simp, ?_⟩
      intro i
      cases v.testBit i <;> simp [bit]
    · exact ⟨v, some v, .prev old, Reach.prev old, fun _ h => h, by simp [bit]⟩
  | join _ _ ih1 ih2 =>
    obtain ⟨l,a,hl,ha,le1,b1⟩ := ih1
    obtain ⟨r,b,hr,hb,le2,b2⟩ := ih2
    refine ⟨l ||| r, joinHi a b, .join hl hr, known_join ha hb, ?_, ?_⟩
    · intro i
      simp only [Nat.testBit_or, bit_join, Bool.or_eq_true]
      exact Or.imp (le1 i) (le2 i)
    · intro i
      cases e : x.testBit i <;> simp [Nat.testBit_or, bit_join, b1, b2, e]
  | meet _ _ ih1 ih2 =>
    obtain ⟨l,a,hl,ha,le1,b1⟩ := ih1
    obtain ⟨r,b,hr,hb,le2,b2⟩ := ih2
    refine ⟨l &&& r, meetHi a b, .meet hl hr, known_meet ha hb, ?_, ?_⟩
    · intro i
      simp only [Nat.testBit_and, bit_meet, Bool.and_eq_true]
      exact And.imp (le1 i) (le2 i)
    · intro i
      cases e : x.testBit i <;> simp [Nat.testBit_and, bit_meet, b1, b2, e]

/-- Lists all possible signals. When adjoining x, a monotone expression is
specified by its values with x false and x true. -/
def values : List Nat → List Nat
  | [] => [0]
  | x :: hist =>
    let old := values hist
    (old.flatMap fun u => (x :: old.map (fun v => x &&& v)).map (fun t => u ||| t)).eraseDups

private theorem empty_value {v : Nat} (h : Reach [] v) : v = 0 := by
  induction h with
  | zero => rfl
  | prev hv => simp at hv
  | join _ _ a b => simp [a,b]
  | meet _ _ a b => simp [a,b]

private theorem in_values {hist : List Nat} {v : Nat} (hv : Reach hist v) : v ∈ values hist := by
  induction hist generalizing v with
  | nil => simp [values, empty_value hv]
  | cons x old ih =>
    obtain ⟨l,hi,hl,hh,le,atBit⟩ := split_input hv
    change v ∈ (List.flatMap _ (values old)).eraseDups
    rw [List.mem_eraseDups]
    apply List.mem_flatMap.mpr
    refine ⟨l,ih hl,List.mem_map.mpr ?_⟩
    cases hi with
    | none =>
      refine ⟨x,by simp,?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      cases e : x.testBit i <;> simp [Nat.testBit_or, atBit, bit, e]
    | some u =>
      refine ⟨x &&& u,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,ih hh,rfl⟩),?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      cases e : x.testBit i <;> simp [Nat.testBit_or, Nat.testBit_and, atBit, bit, e]
      cases lbit : l.testBit i <;> simp [lbit, show l.testBit i = true → u.testBit i = true from le i]

private theorem lift_previous {h : List Nat} {x v : Nat} (hv : Reach h v) : Reach (x :: h) v := by
  induction hv with
  | zero => exact .zero
  | prev mem => exact .prev (List.mem_cons_of_mem _ mem)
  | join _ _ a b => exact .join a b
  | meet _ _ a b => exact .meet a b

/-- Membership in the finite list is equivalent to generation, at every bit
position simultaneously. -/
theorem mem_values_iff {history : List Nat} {v : Nat} : v ∈ values history ↔ Reach history v := by
  refine ⟨?_,in_values⟩
  induction history generalizing v with
  | nil => intro hv; rw [show v=0 by simpa [values] using hv]; exact .zero
  | cons x hist ih =>
    intro hv
    change v ∈ (List.flatMap _ (values hist)).eraseDups at hv
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hv)
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    apply Reach.join (lift_previous (ih hu))
    rcases List.mem_cons.mp ht with rfl | rest
    · exact .prev (by simp)
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp rest
      exact .meet (.prev (by simp)) (lift_previous (ih hw))


private theorem zero_at {ws : List Nat} {v p : Nat} (h : Reach ws v)
    (no : ∀ a ∈ ws, a.testBit p = false) : v.testBit p = false := by
  induction h with
  | zero => simp
  | prev m => exact no _ m
  | join _ _ a b => simp [Nat.testBit_or,a,b]
  | meet _ _ a b => simp [Nat.testBit_and,a,b]

private theorem monotone_at {ws : List Nat} {v p q : Nat} (h : Reach ws v)
    (le : ∀ a ∈ ws, a.testBit p = true → a.testBit q = true) :
    v.testBit p = true → v.testBit q = true := by
  induction h with
  | zero => simp
  | prev m => exact le _ m
  | join _ _ a b => simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.imp a b
  | meet _ _ a b => simp only [Nat.testBit_and,Bool.and_eq_true]; exact And.imp a b

private def meetAll : List Nat → Nat
  | [] => 0
  | a :: as => as.foldl (· &&& ·) a

private def term (ws : List Nat) (p : Nat) : Nat :=
  meetAll (ws.filter (fun w => w.testBit p))

private theorem fold_and_bit (ls : List Nat) (a i : Nat) :
    (ls.foldl (· &&& ·) a).testBit i = (a.testBit i && ls.all (fun x => x.testBit i)) := by
  induction ls generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.testBit_and, Bool.and_assoc]

private theorem and_reach {ws : List Nat} {ls : List Nat} (h : ∀ v ∈ ls, Reach ws v) {a : Nat}
    (ha : Reach ws a) : Reach ws (ls.foldl (· &&& ·) a) := by
  induction ls generalizing a with
  | nil => exact ha
  | cons v vs ih => exact ih (fun y hy => h y (by simp [hy])) (.meet ha (h v (by simp)))

private theorem term_reach (ws : List Nat) (p : Nat) : Reach ws (term ws p) := by
  unfold term
  cases eq : ws.filter (fun w => w.testBit p) with
  | nil => exact .zero
  | cons x xs =>
    have subset (v : Nat) (hv : v ∈ x :: xs) : v ∈ ws :=
      (List.mem_filter.mp (eq ▸ hv)).1
    exact and_reach (fun v hv => .prev (subset v (by simp [hv]))) (.prev (subset x (by simp)))

private theorem term_bit {ws : List Nat} {p : Nat} (nonempty : ∃ v ∈ ws, v.testBit p = true) (q : Nat) :
    (term ws p).testBit q = true ↔ ∀ v ∈ ws, v.testBit p = true → v.testBit q = true := by
  let chosen := ws.filter (fun w => w.testBit p)
  have inside (v : Nat) : v ∈ chosen ↔ v ∈ ws ∧ v.testBit p = true := List.mem_filter
  have some : chosen ≠ [] := by
    obtain ⟨v,mem,on⟩ := nonempty
    exact List.ne_nil_of_mem ((inside v).mpr ⟨mem,on⟩)
  have eq : (meetAll chosen).testBit q = true ↔ ∀ v ∈ chosen, v.testBit q = true := by
    cases e : chosen with
    | nil => exact False.elim (some e)
    | cons a rest => simp [meetAll,fold_and_bit,List.all_eq_true]
  change (meetAll chosen).testBit q = true ↔ _
  rw [eq]
  exact ⟨fun h v mem on => h v ((inside v).mpr ⟨mem,on⟩),
    fun h v mem => h v ((inside v).mp mem).1 ((inside v).mp mem).2⟩

/-- Test whether the intersection of all observations true at each positive
bit is itself positive there and contained in the requested word. -/
def accepts (width target : Nat) (ws : List Nat) : Bool :=
  (List.range width).all fun p => !target.testBit p ||
    ((term ws p).testBit p && (((term ws p) &&& target) == term ws p))

theorem accepts_of_reach {ws : List Nat} {target : Nat} (h : Reach ws target) (width : Nat) :
    accepts width target ws = true := by
  apply List.all_eq_true.mpr
  intro p _
  by_cases t : target.testBit p = true
  · have existsOn : ∃ v ∈ ws, v.testBit p = true := by
      by_contra! allOff
      have off := zero_at (p := p) h (fun v hv => Bool.eq_false_iff.mpr (allOff v hv))
      simp [t] at off
    have on := (term_bit existsOn p).mpr (fun _ _ y => y)
    have sub : (term ws p &&& target) = term ws p := by
      apply Nat.eq_of_testBit_eq
      intro q
      rw [Nat.testBit_and]
      cases s : (term ws p).testBit q with
      | false => simp
      | true =>
        have targetOn := monotone_at h ((term_bit existsOn q).mp s) t
        simp [targetOn]
    simp [t,on,sub]
  · simp [Bool.eq_false_iff.mpr t]

private def joinAll (xs : List Nat) : Nat := xs.foldr (· ||| ·) 0

private theorem join_bit (xs : List Nat) (q : Nat) :
    (joinAll xs).testBit q = true ↔ ∃ z ∈ xs, z.testBit q = true := by
  induction xs with
  | nil => simp [joinAll]
  | cons x xs ih =>
    change (x ||| joinAll xs).testBit q = true ↔ _
    simp [Nat.testBit_or, ih]

private theorem joined {ws xs : List Nat} (gen : ∀ x ∈ xs, Reach ws x) : Reach ws (joinAll xs) := by
  induction xs with
  | nil => exact .zero
  | cons x xs ih =>
    exact .join (gen x (by simp)) (ih (fun y hy => gen y (by simp [hy])))

/-- This finite test decides exact representability by an AND/OR expression
on the supplied observations. It keeps the convention that the empty
expression evaluates to false. -/
theorem accepts_iff {ws : List Nat} {target width : Nat} (bound : target < 2^width) :
    accepts width target ws = true ↔ Reach ws target := by
  refine ⟨?_,fun h => accepts_of_reach h width⟩
  intro yes
  let ps := (List.range width).filter (fun p => target.testBit p)
  let ts := ps.map (term ws)
  have data {p : Nat} (hp : p ∈ ps) :
      (term ws p).testBit p = true ∧ (term ws p &&& target) = term ws p := by
    obtain ⟨mem,on⟩ := List.mem_filter.mp hp
    simpa [on] using List.all_eq_true.mp yes p mem
  have eq : joinAll ts = target := by
    apply Nat.eq_of_testBit_eq
    intro q
    apply Bool.eq_iff_iff.mpr
    rw [join_bit]
    constructor
    · rintro ⟨v,mem,on⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      have sub := congrArg (fun x : Nat => x.testBit q) (data hp).2
      simpa [Nat.testBit_and,on] using sub
    · intro hq
      have small : q < width := by
        by_contra! le
        have f := Nat.testBit_lt_two_pow (i:=q) (bound.trans_le (Nat.pow_le_pow_right (by decide) le))
        simp [hq] at f
      have inside : q ∈ ps := List.mem_filter.mpr ⟨List.mem_range.mpr small,hq⟩
      exact ⟨term ws q,List.mem_map_of_mem (f:=term ws) inside,(data inside).1⟩
  rw [← eq]
  apply joined
  intro v hv
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
  exact term_reach ws p

abbrev Pair := Nat × Nat

/-- Process the distinguished AND gates in time order. Each operand unions
its fixed raw observations with an expression in preceding gate outputs. -/
def Stages : List Pair → List Nat → List Nat → Prop
  | [], history, result => result = history
  | (a,b) :: rest, history, result => ∃ u v, Reach history u ∧ Reach history v ∧
      Stages rest (((a ||| u) &&& (b ||| v)) :: history) result

private def extendSignals (h : List Nat) (p : Pair) : List Nat :=
  let old := values h
  let left := (old.map (fun u => p.1 ||| u)).eraseDups
  let right := (old.map (fun v => p.2 ||| v)).eraseDups
  (left.flatMap (fun u => right.map (u &&& ·))).eraseDups

private theorem mem_extend {h : List Nat} {p : Pair} {w : Nat} :
    w ∈ extendSignals h p ↔
      ∃ u v, Reach h u ∧ Reach h v ∧ (p.1 ||| u) &&& (p.2 ||| v) = w := by
  simp only [extendSignals, List.mem_eraseDups, List.mem_flatMap, List.mem_map, mem_values_iff]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,e⟩
    exact ⟨u,v,hu,hv,e⟩
  · rintro ⟨u,v,hu,hv,e⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,e⟩

private theorem compose {xs ys : List Nat} {v : Nat} (h : Reach xs v)
    (sub : ∀ t ∈ xs, Reach ys t) : Reach ys v := by
  induction h with
  | zero => exact .zero
  | prev hv => exact sub _ hv
  | join _ _ a b => exact .join a b
  | meet _ _ a b => exact .meet a b

private def arms (ps : List Pair) : List Nat := ps.flatMap (fun p => [p.1,p.2])

private theorem in_arms {ps : List Pair} {p : Pair} (hp : p ∈ ps) :
    p.1 ∈ arms ps ∧ p.2 ∈ arms ps := by
  exact ⟨List.mem_flatMap.mpr ⟨p,hp,by simp⟩,List.mem_flatMap.mpr ⟨p,hp,by simp⟩⟩

private theorem stages_bound {ps : List Pair} {h r env : List Nat} (run : Stages ps h r)
    (start : ∀ v ∈ h, Reach env v) (available : ∀ p ∈ ps, Reach env p.1 ∧ Reach env p.2) :
    ∀ v ∈ r, Reach env v := by
  induction ps generalizing h with
  | nil => exact run ▸ start
  | cons p ps ih =>
    obtain ⟨u,v,hu,hv,branch⟩ := run
    apply ih branch
    · intro t ht
      rcases List.mem_cons.mp ht with e | old
      · rw [e]
        have ab := available p (by simp)
        exact .meet (.join ab.1 (compose hu start)) (.join ab.2 (compose hv start))
      · exact start _ old
    · exact fun z mem => available z (by simp [mem])

private theorem optimistic {ps : List Pair} {h r : List Nat} {target : Nat}
    (run : Stages ps h r) (done : Reach r target) (width : Nat) :
    accepts width target (h ++ arms ps) = true := by
  apply accepts_of_reach
  apply compose done
  apply stages_bound run
  · exact fun v hv => .prev (List.mem_append_left _ hv)
  · intro p mem
    exact ⟨.prev (List.mem_append_right _ (in_arms mem).1), .prev (List.mem_append_right _ (in_arms mem).2)⟩

/-- Decide whether a sequence of distinguished AND gates can produce a
target, allowing arbitrary monotone expressions between successive gates. -/
def feasible (width target : Nat) : List Pair → List Nat → Bool
  | [], h => accepts width target h
  | p :: ps, h =>
    accepts width target (h ++ arms (p :: ps)) &&
      (extendSignals h p).any (fun w => feasible width target ps (w :: h))

theorem feasible_iff {width target : Nat} (bound : target < 2^width) (ps : List Pair) (h : List Nat) :
    feasible width target ps h = true ↔ ∃ r, Stages ps h r ∧ Reach r target := by
  induction ps generalizing h with
  | nil => simp [feasible, Stages, accepts_iff bound]
  | cons p ps ih =>
    simp only [feasible, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨_,w,hw,ok⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := mem_extend.mp hw
      obtain ⟨r,hr,done⟩ := (ih _).mp ok
      exact ⟨r,⟨u,v,hu,hv,hr⟩,done⟩
    · rintro ⟨r,run,done⟩
      refine ⟨optimistic run done width,?_⟩
      obtain ⟨u,v,hu,hv,step⟩ := run
      exact ⟨_,mem_extend.mpr ⟨u,v,hu,hv,rfl⟩,(ih _).mpr ⟨r,step,done⟩⟩

private def reorder (width target : Nat) : Nat → List Pair → List Nat → Bool
  | 0, _, h => accepts width target h
  | n+1, ps, h =>
    accepts width target (h ++ arms ps) && ps.any fun p =>
      (extendSignals h p).any fun w => reorder width target n (ps.erase p) (w :: h)

/-- Search over every order, sharing the computation for common prefixes. -/
def someOrder (width target : Nat) (ps : List Pair) (h : List Nat) : Bool :=
  reorder width target ps.length ps h

theorem someOrder_iff {width target : Nat} (bound : target < 2^width) (ps : List Pair) (h : List Nat) :
    someOrder width target ps h = true ↔
      ∃ order r, order.Perm ps ∧ Stages order h r ∧ Reach r target := by
  unfold someOrder
  generalize size : ps.length = n
  induction n generalizing ps h with
  | zero =>
    have nil := List.length_eq_zero_iff.mp size
    subst ps
    simp [reorder, Stages, accepts_iff bound]
  | succ n ih =>
    simp only [reorder, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨_,p,hp,w,hw,ok⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := mem_extend.mp hw
      have len : (ps.erase p).length = n := by rw [List.length_erase_of_mem hp,size]; rfl
      obtain ⟨order,r,per,run,done⟩ := (ih _ _ len).mp ok
      exact ⟨p :: order,r,(per.cons p).trans (List.perm_cons_erase hp).symm,⟨u,v,hu,hv,run⟩,done⟩
    · rintro ⟨order,r,per,run,done⟩
      have optimistic' : accepts width target (h ++ arms ps) = true := by
        apply accepts_of_reach
        apply compose done
        apply stages_bound run
        · exact fun v hv => .prev (List.mem_append_left _ hv)
        · intro p mem
          have hp := in_arms (per.mem_iff.mp mem)
          exact ⟨.prev (List.mem_append_right _ hp.1),.prev (List.mem_append_right _ hp.2)⟩
      refine ⟨optimistic',?_⟩
      cases order with
      | nil => have zero := per.length_eq; simp [size] at zero
      | cons p order =>
        have hp : p ∈ ps := per.mem_iff.mp (by simp)
        have len : (ps.erase p).length = n := by rw [List.length_erase_of_mem hp,size]; rfl
        obtain ⟨u,v,hu,hv,step⟩ := run
        refine ⟨p,hp,_,mem_extend.mpr ⟨u,v,hu,hv,rfl⟩,(ih _ _ len).mpr ?_⟩
        exact ⟨order,r,(per.trans (List.perm_cons_erase hp)).cons_inv,step,done⟩

private def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

private theorem pack_bit (f : Nat → Bool) (n j : Nat) :
    (pack f n).testBit j = (decide (j<n) && f j) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    rcases Nat.lt_trichotomy j n with left | rfl | right
    · have next : j < n+1 := by omega
      cases f n <;> simp [left,next,Nat.ne_of_gt left]
    · cases f j <;> simp
    · have next : ¬j < n+1 := by omega
      cases f n <;> simp [next,Nat.not_lt_of_ge right.le, Nat.ne_of_lt right]

/-- Read the specified bit positions in the given order. Repeated positions
are allowed. -/
def project (points : List Nat) (w : Nat) : Nat :=
  pack (fun j => w.testBit (points.getD j 0)) points.length

private theorem project_zero (points : List Nat) : project points 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  simp [project,pack_bit]

private theorem project_join (points : List Nat) (a b : Nat) :
    project points (a ||| b) = project points a ||| project points b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < points.length <;> simp [project,pack_bit,Nat.testBit_or,h]

private theorem project_meet (points : List Nat) (a b : Nat) :
    project points (a &&& b) = project points a &&& project points b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < points.length <;> simp [project,pack_bit,Nat.testBit_and,h]

private theorem project_bound (points : List Nat) (w : Nat) :
    project points w < 2^points.length := by
  by_contra! wide
  obtain ⟨j,le,on⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow wide
  simp [project, pack_bit, Nat.not_lt_of_ge le] at on

private theorem project_reach (points : List Nat) {h : List Nat} {v : Nat} (hv : Reach h v) :
    Reach (h.map (project points)) (project points v) := by
  induction hv with
  | zero => rw [project_zero]; exact .zero
  | prev mem => exact .prev (List.mem_map_of_mem (f:=project points) mem)
  | join _ _ a b => rw [project_join]; exact .join a b
  | meet _ _ a b => rw [project_meet]; exact .meet a b

def projectPair (points : List Nat) (p : Pair) : Pair := (project points p.1,project points p.2)

private theorem project_stages (points : List Nat) {ps : List Pair} {h r : List Nat} (run : Stages ps h r) :
    Stages (ps.map (projectPair points)) (h.map (project points)) (r.map (project points)) := by
  induction ps generalizing h with
  | nil => exact congrArg (List.map _) run
  | cons p ps ih =>
    obtain ⟨u,v,hu,hv,rest⟩ := run
    refine ⟨_,_,project_reach points hu,project_reach points hv,?_⟩
    simpa [projectPair, project_meet, project_join] using ih rest

/-- Failure on any restriction excludes the original candidate family. -/
theorem someOrder_project {width target : Nat} (bound : target < 2^width) (points : List Nat)
    {ps : List Pair} {h : List Nat} (yes : someOrder width target ps h = true) :
    someOrder points.length (project points target) (ps.map (projectPair points)) (h.map (project points)) = true := by
  obtain ⟨order,r,perm,run,done⟩ := (someOrder_iff bound ps h).mp yes
  exact (someOrder_iff (project_bound points target) _ _).mpr
    ⟨_,_,perm.map _,project_stages points run,project_reach points done⟩

/-- An explicit sequence of enhancements witnesses a successful order. -/
def verifyTrace (width target : Nat) : List Pair → List Pair → List Nat → Bool
  | [], [], h => accepts width target h
  | (a,b)::ps, (u,v)::extra, h =>
    decide (u < 2^width) && decide (v < 2^width) && accepts width u h && accepts width v h &&
      verifyTrace width target ps extra (((a ||| u) &&& (b ||| v)) :: h)
  | _, _, _ => false

theorem verifyTrace_sound {width target : Nat} (bound : target < 2^width) {ps extra : List Pair}
    {h : List Nat} (pass : verifyTrace width target ps extra h = true) :
    ∃ r, Stages ps h r ∧ Reach r target := by
  induction ps generalizing extra h with
  | nil =>
    cases extra with
    | nil => exact ⟨h,rfl,(accepts_iff bound).mp pass⟩
    | cons p ps => simp [verifyTrace] at pass
  | cons p ps ih =>
    cases extra with
    | nil => simp [verifyTrace] at pass
    | cons e es =>
      rcases p with ⟨a,b⟩
      rcases e with ⟨u,v⟩
      simp only [verifyTrace,Bool.and_eq_true,decide_eq_true_eq] at pass
      obtain ⟨⟨⟨⟨ub,vb⟩,okU⟩,okV⟩,next⟩ := pass
      obtain ⟨r,run,done⟩ := ih next
      exact ⟨r,⟨u,v,(accepts_iff ub).mp okU,(accepts_iff vb).mp okV,run⟩,done⟩

#print axioms mem_values_iff
#print axioms accepts_iff
#print axioms someOrder_iff
#print axioms someOrder_project
#print axioms verifyTrace_sound
end PEqualNP.MonotoneSignalClosure
