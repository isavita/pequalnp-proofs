import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Bits

/-!
# Simultaneous synthesis of unions

Input signals and requested signals are bit masks. One binary OR gate appends
the union of two available masks. A wire can feed arbitrarily many gates. To
supply a missing operand for an unresolved request, the checker searches for
a union of two available masks contained in that request.
-/

namespace PEqualNP.OrGateSynthesis
open Finset

/-- A strictly smaller pair of existing masks already generates this mask. -/
def ready (pool : List Nat) (w : Nat) : Bool :=
  pool.any fun a => a < w && pool.any fun b => b < w && (a ||| b) == w

private theorem ready_iff (pool : List Nat) (w : Nat) :
    ready pool w = true ↔ ∃ a ∈ pool, ∃ b ∈ pool, a < w ∧ b < w ∧ a ||| b = w := by
  simp only [ready, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  aesop

/-- The noninput signals used by a straight-line OR circuit. Strictly smaller
parents allow these signals to be evaluated in increasing numerical order. -/
def CanBuild (seeds required : List Nat) (budget : Nat) : Prop :=
  ∃ used : Finset Nat, required.toFinset ⊆ used ∧ used.card ≤ budget ∧
    ∀ w ∈ used, ∃ a ∈ seeds.toFinset ∪ used, ∃ b ∈ seeds.toFinset ∪ used,
      a < w ∧ b < w ∧ a ||| b = w

private def below (x w : Nat) : Bool := (x ||| w) == w

private theorem parent_below {a b w : Nat} (h : below (a ||| b) w = true) :
    below a w = true ∧ below b w = true := by
  have hab : (a ||| b) ||| w = w := beq_iff_eq.mp h
  constructor
  · apply beq_iff_eq.mpr
    calc
      a ||| w = a ||| ((a ||| b) ||| w) := congrArg (a ||| ·) hab.symm
      _ = w := by rwa [←Nat.or_assoc, ←Nat.or_assoc, Nat.or_self]
  · apply beq_iff_eq.mpr
    calc
      b ||| w = b ||| ((a ||| b) ||| w) := congrArg (b ||| ·) hab.symm
      _ = w := by rwa [Nat.or_comm a b, ←Nat.or_assoc, ←Nat.or_assoc, Nat.or_self, Nat.or_comm b a]

private def extensions (pool : List Nat) (w : Nat) : List Nat :=
  let ps := pool.filter fun a => a < w && below a w
  (ps.flatMap fun a => ps.filterMap fun b =>
    let c := a ||| b
    if a < b && c < w && !pool.contains c then some c else none).dedup

private theorem extension_mem {pool : List Nat} {a b c w : Nat}
    (ha : a ∈ pool) (hb : b ∈ pool) (sa : a < c) (sb : b < c)
    (hc : c < w) (join : a ||| b = c) (contained : below c w = true) (fresh : c ∉ pool) :
    c ∈ extensions pool w := by
  have sub := parent_below (join.symm ▸ contained)
  let ps := pool.filter fun v => v < w && below v w
  have pa : a ∈ ps := List.mem_filter.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (sa.trans hc), sub.1⟩⟩
  have pb : b ∈ ps := List.mem_filter.mpr ⟨hb, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (sb.trans hc), sub.2⟩⟩
  have diff : a ≠ b := by rintro rfl; rw [Nat.or_self] at join; omega
  apply List.mem_dedup.mpr
  rcases lt_or_gt_of_ne diff with lt | lt
  · apply List.mem_flatMap.mpr
    exact ⟨a,pa,List.mem_filterMap.mpr ⟨b,pb,by simp [join,lt,hc,fresh]⟩⟩
  · apply List.mem_flatMap.mpr
    exact ⟨b,pb,List.mem_filterMap.mpr ⟨a,pa,by simp [Nat.or_comm b a, join,lt,hc,fresh]⟩⟩

private theorem has_extension {seeds known : List Nat} {used : Finset Nat} {w : Nat}
    (joins : ∀ v ∈ used, ∃ a ∈ seeds.toFinset ∪ used, ∃ b ∈ seeds.toFinset ∪ used,
      a < v ∧ b < v ∧ a ||| b = v)
    (hw : w ∈ used) (pending : ready (seeds ++ known) w = false) :
    ∃ c ∈ extensions (seeds ++ known) w, c ∈ used ∧ c ∉ seeds ++ known := by
  let pool := seeds ++ known
  let missing := used.filter fun c => c ∉ pool ∧ below c w = true
  have inside {c} (hc : c ∈ seeds.toFinset ∪ used) (out : c ∉ pool) : c ∈ used := by
    rcases Finset.mem_union.mp hc with h | h
    · exact False.elim (out (List.mem_append_left _ (List.mem_toFinset.mp h)))
    · exact h
  obtain ⟨a,ha,b,hb,sa,sb,ab⟩ := joins w hw
  have proper : below (a ||| b) w = true := by simp [below, ab]
  obtain ⟨subA,subB⟩ := parent_below proper
  have nonempty : ∃ t ∈ missing, t < w := by
    by_cases aIn : a ∈ pool
    · by_cases bIn : b ∈ pool
      · exact False.elim (Bool.false_ne_true (pending.symm.trans ((ready_iff pool w).mpr ⟨a,aIn,b,bIn,sa,sb,ab⟩)))
      · exact ⟨b,Finset.mem_filter.mpr ⟨inside hb bIn,bIn,subB⟩,sb⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨inside ha aIn,aIn,subA⟩,sa⟩
  obtain ⟨witness, member, less⟩ := nonempty
  let c := missing.min' ⟨witness,member⟩
  have cm : c ∈ missing := Finset.min'_mem _ _
  have least {t} (ht : t ∈ missing) : c ≤ t := Finset.min'_le _ _ ht
  have cw := (least member).trans_lt less
  obtain ⟨inUsed,fresh,contained⟩ := Finset.mem_filter.mp cm
  obtain ⟨l,hl,r,hr,sl,sr,eq⟩ := joins c inUsed
  have subs := parent_below (eq.symm ▸ contained)
  have avail {v : Nat} (hv : v ∈ seeds.toFinset ∪ used) (sv : v < c) (sub : below v w = true) :
      v ∈ pool := by
    by_contra out
    have mem : v ∈ missing := Finset.mem_filter.mpr ⟨inside hv out, out, sub⟩
    exact (Nat.not_le_of_gt sv) (least mem)
  have pl := avail hl sl subs.1
  have pr := avail hr sr subs.2
  exact ⟨c,extension_mem pl pr sl sr cw eq contained fresh,inUsed,fresh⟩

/-- With a fixed budget, test whether all still-required signals can be built.
A successful leaf has a strictly smaller pair of parents for every signal. -/
def search (seeds : List Nat) (budget : Nat) : Nat → List Nat → Bool
  | 0, known => decide (known.length ≤ budget) && known.all (ready (seeds ++ known))
  | fuel + 1, known =>
    if budget < known.length then false else
    match known.find? (fun w => !ready (seeds ++ known) w) with
    | none => true
    | some w => known.length < budget &&
        (extensions (seeds ++ known) w).any fun c => search seeds budget fuel (c :: known)

private theorem all_ready {seeds known : List Nat}
    (h : known.find? (fun w => !ready (seeds ++ known) w) = none) :
    known.all (ready (seeds ++ known)) = true := by
  apply List.all_eq_true.mpr
  intro w hw
  have h' := List.find?_eq_none.mp h w hw
  simpa using h'

theorem search_of_build {seeds known : List Nat} {budget fuel : Nat} (nd : known.Nodup)
    (room : budget ≤ known.length + fuel) (build : CanBuild seeds known budget) :
    search seeds budget fuel known = true := by
  induction fuel generalizing known with
  | zero =>
    obtain ⟨used,sub,size,joins⟩ := build
    have le := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at le
    have same : known.toFinset = used := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd]; omega)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (by omega), List.all_eq_true.mpr ?_⟩
    intro w hw
    obtain ⟨a,ha,b,hb,sa,sb,ab⟩ := joins w (sub (List.mem_toFinset.mpr hw))
    rw [←same] at ha hb
    exact (ready_iff _ _).mpr ⟨a,by simpa using ha,b,by simpa using hb,sa,sb,ab⟩
  | succ fuel ih =>
    obtain ⟨used,sub,size,joins⟩ := build
    have len := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at len
    simp only [search, show ¬ budget < known.length by omega, ↓reduceIte]
    split
    · rfl
    · rename_i w found
      have hw := List.mem_of_find?_eq_some found
      have pending : ready (seeds ++ known) w = false := by simpa using List.find?_some found
      obtain ⟨c,mem,avail,fresh⟩ := has_extension joins (sub (List.mem_toFinset.mpr hw)) pending
      have off : c ∉ known := fun yes => fresh (List.mem_append_right _ yes)
      have next := List.nodup_cons.mpr ⟨off,nd⟩
      have subset : (c :: known).toFinset ⊆ used := by simpa using Finset.insert_subset_iff.mpr ⟨avail,sub⟩
      have small := Finset.card_le_card subset
      rw [List.toFinset_card_of_nodup next, List.length_cons] at small
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (by omega), List.any_eq_true.mpr ⟨c,mem,?_⟩⟩
      exact ih next (by simp; omega) ⟨used,subset,size,joins⟩

private theorem complete_at_leaf {seeds known : List Nat} {budget : Nat}
    (bound : known.length ≤ budget) (all : known.all (ready (seeds ++ known)) = true) :
    CanBuild seeds known budget := by
  refine ⟨known.toFinset,Finset.Subset.rfl, (List.toFinset_card_le _).trans bound, ?_⟩
  intro w hw
  obtain ⟨a,ha,b,hb,sa,sb,ab⟩ := (ready_iff _ _).mp (List.all_eq_true.mp all w (List.mem_toFinset.mp hw))
  exact ⟨a,by simpa using ha,b,by simpa using hb,sa,sb,ab⟩

private theorem build_of_search {seeds known : List Nat} {budget fuel : Nat}
    (checked : search seeds budget fuel known = true) : CanBuild seeds known budget := by
  induction fuel generalizing known with
  | zero =>
    obtain ⟨small,ready⟩ := Bool.and_eq_true_iff.mp checked
    exact complete_at_leaf (of_decide_eq_true small) ready
  | succ fuel ih =>
    simp only [search] at checked
    split at checked
    · contradiction
    · rename_i le
      split at checked
      · rename_i none
        exact complete_at_leaf (Nat.le_of_not_lt le) (all_ready none)
      · obtain ⟨_,step⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨c,_,yes⟩ := List.any_eq_true.mp step
        obtain ⟨used,sub,size,joins⟩ := ih yes
        refine ⟨used,?_,size,joins⟩
        intro v hv
        exact sub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv)))

/-- Decide the existence of a shared binary OR circuit using at most `budget`
noninput signals. Inputs and repeated requests are free. -/
theorem check_iff (seeds requested : List Nat) (budget : Nat) :
    let needed := (requested.filter fun w => !seeds.contains w).dedup
    search seeds budget (budget - needed.length) needed = true ↔ CanBuild seeds needed budget := by
  intro needed
  exact ⟨build_of_search, search_of_build (List.nodup_dedup _) (by omega)⟩

/- A bounded table of attainable pairwise unions avoids repeating the same
quadratic scan for every required operand. Each bit is indexed by a mask. -/
private def unionBit (a b : Nat) : Nat :=
  let w := a ||| b
  if a < w ∧ b < w then 1 <<< w else 0

private def adds (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => unionBit a b ||| adds a bs

private def pairs : List Nat → Nat
  | [] => 0
  | a :: more => adds a more ||| pairs more

private theorem adds_bit (a : Nat) (xs : List Nat) (w : Nat) :
    (adds a xs).testBit w = true ↔ ∃ b ∈ xs, a < w ∧ b < w ∧ a ||| b = w := by
  have point (b : Nat) : (unionBit a b).testBit w = true ↔ a < w ∧ b < w ∧ a ||| b = w := by
    by_cases h : a < a ||| b ∧ b < a ||| b
    · unfold unionBit
      rw [ite_eq_left h,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
      exact ⟨fun eq => eq ▸ ⟨h.1,h.2,rfl⟩,And.right ∘ And.right⟩
    · simp [unionBit,h]
      rintro ha hb eq
      exact h (eq ▸ ⟨ha,hb⟩)
  induction xs with
  | nil => simp [adds]
  | cons b bs ih => simp [adds,Nat.testBit_or,point,ih]

private theorem cons_ready (a : Nat) (xs : List Nat) (w : Nat) :
    ready (a :: xs) w = true ↔ ready xs w = true ∨ (adds a xs).testBit w = true := by
  simp only [ready_iff,adds_bit,List.mem_cons]
  constructor
  · rintro ⟨l,hl,r,hr,sl,sr,eq⟩
    rcases hl with rfl | hl <;> rcases hr with rfl | hr
    · rw [Nat.or_self] at eq; omega
    · exact Or.inr ⟨r,hr,sl,sr,eq⟩
    · exact Or.inr ⟨l,hl,sr,sl,Nat.or_comm _ _ ▸ eq⟩
    · exact Or.inl ⟨l,hl,r,hr,sl,sr,eq⟩
  · rintro (⟨l,hl,r,hr,rest⟩ | ⟨r,hr,rest⟩)
    · exact ⟨l,Or.inr hl,r,Or.inr hr,rest⟩
    · exact ⟨a,Or.inl rfl,r,Or.inr hr,rest⟩

private theorem pairs_bit (xs : List Nat) (w : Nat) :
    (pairs xs).testBit w = ready xs w := by
  induction xs with
  | nil => simp [pairs,ready]
  | cons a xs ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [pairs,Nat.testBit_or,Bool.or_eq_true,ih,cons_ready]
    exact or_comm

private def indexed (seeds : List Nat) (budget : Nat) : Nat → List Nat → Nat → Bool
  | 0, known, cache => decide (known.length ≤ budget) && known.all (Nat.testBit cache)
  | fuel + 1, known, cache =>
    if budget < known.length then false else
    match known.find? (fun w => !cache.testBit w) with
    | none => true
    | some w => known.length < budget && (extensions (seeds ++ known) w).any fun c =>
      indexed seeds budget fuel (c :: known) (cache ||| adds c (seeds ++ known))

private theorem indexed_eq (seeds : List Nat) (budget fuel : Nat) (known : List Nat) (cache : Nat)
    (cached : ∀ w, cache.testBit w = ready (seeds ++ known) w) :
    indexed seeds budget fuel known cache = search seeds budget fuel known := by
  induction fuel generalizing known cache with
  | zero => simp only [indexed,search,funext cached]
  | succ fuel ih =>
    simp only [indexed,search,funext cached]
    split
    · rfl
    · split
      · rfl
      · congr 2
        funext c
        apply ih
        intro w
        apply Bool.eq_iff_iff.mpr
        have same : ready (seeds ++ c :: known) w = ready (c :: (seeds ++ known)) w := by
          apply Bool.eq_iff_iff.mpr
          have mem (z : Nat) : z ∈ seeds ++ c :: known ↔ z ∈ c :: (seeds ++ known) := by
            simp only [List.mem_append,List.mem_cons]
            tauto
          simp only [ready_iff,mem]
        rw [same,cons_ready,Nat.testBit_or,Bool.or_eq_true,cached]

/-- Use a bit table for small mask alphabets and the general search elsewhere.
The two implementations agree for every input and every fuel budget. -/
def indexedSearch (seeds : List Nat) (budget fuel : Nat) (known : List Nat) : Bool :=
  if (seeds ++ known).all (fun w => w < 4096) then
    indexed seeds budget fuel known (pairs (seeds ++ known))
  else search seeds budget fuel known

theorem indexedSearch_eq (seeds : List Nat) (budget fuel : Nat) (known : List Nat) :
    indexedSearch seeds budget fuel known = search seeds budget fuel known := by
  unfold indexedSearch
  split
  · exact indexed_eq seeds budget fuel known _ (pairs_bit _)
  · rfl

/-! ## Certificates for a shared OR budget -/

/-- Candidate intermediates for a requested mask. The numerical bit set is a
branch-selection hint. The list covers every proper submask of the request. -/
structure Menu where
  goal : Nat
  candidates : List Nat
  hint : Nat
deriving Inhabited

def menuValid (required : List Nat) (m : Menu) : Bool :=
  required.contains m.goal && (List.range m.goal).all fun c =>
    (c ||| m.goal) != m.goal || m.candidates.contains c

private def bitCountCap : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x == 0 then 0 else 1 + bitCountCap n (x &&& (x-1))

private def score (available joins : Nat) (m : Menu) : Nat :=
  let e := joins &&& m.hint
  bitCountCap 7 (e ^^^ (e &&& available))

private def choose (available joins : Nat) : List Menu → Option Menu
  | [] => none
  | r :: rs =>
    let other := choose available joins rs
    if joins.testBit r.goal then other else
      match other with
      | none => some r
      | some s => if score available joins r ≤ score available joins s then some r else some s

private theorem chosen {available joins : Nat} {rs : List Menu} {r : Menu}
    (pick : choose available joins rs = some r) : r ∈ rs ∧ joins.testBit r.goal = false := by
  induction rs with
  | nil => simp [choose] at pick
  | cons a rs ih =>
    by_cases done : joins.testBit a.goal = true
    · simp only [choose,done,↓reduceIte] at pick
      exact ⟨List.mem_cons_of_mem _ (ih pick).1,(ih pick).2⟩
    · have off := Bool.eq_false_iff.mpr done
      simp only [choose,off,Bool.false_eq_true,↓reduceIte] at pick
      cases eq : choose available joins rs with
      | none => simp [eq] at pick; exact pick ▸ ⟨List.mem_cons_self,off⟩
      | some b =>
        by_cases less : score available joins a ≤ score available joins b
        · simp [eq,less] at pick; exact pick ▸ ⟨List.mem_cons_self,off⟩
        · simp [eq,less] at pick
          exact ⟨List.mem_cons_of_mem _ (ih (eq.trans (congrArg some pick))).1,
            (ih (eq.trans (congrArg some pick))).2⟩

private theorem extension_details {pool : List Nat} {c w : Nat} (hc : c ∈ extensions pool w) :
    c < w ∧ c ||| w = w ∧ ready pool c = true := by
  obtain ⟨a,ha,hits⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hc)
  obtain ⟨b,hb,make⟩ := List.mem_filterMap.mp hits
  obtain ⟨pa,ia⟩ := List.mem_filter.mp ha
  obtain ⟨pb,ib⟩ := List.mem_filter.mp hb
  dsimp only at make
  split at make
  · rename_i cond
    obtain rfl := Option.some.inj make
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cond
    obtain ⟨⟨_,lt⟩,fresh⟩ := cond
    have sa : a < a ||| b := lt_of_le_of_ne Nat.left_le_or (fun e => by simp [←e,pa] at fresh)
    have sb : b < a ||| b := lt_of_le_of_ne Nat.right_le_or (fun e => by simp [←e,pb] at fresh)
    have x : a ||| w = w := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ia).2
    have y : b ||| w = w := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ib).2
    exact ⟨lt,by rw [Nat.or_assoc,y,x], (ready_iff pool _).mpr ⟨a,pa,b,pb,sa,sb,rfl⟩⟩
  · contradiction

private theorem next_cache (seeds known : List Nat) (c cache : Nat)
    (correct : ∀ w, cache.testBit w = ready (seeds ++ known) w) (w : Nat) :
    (cache ||| adds c (seeds ++ known)).testBit w = ready (seeds ++ c :: known) w := by
  apply Bool.eq_iff_iff.mpr
  have same : ready (seeds ++ c :: known) w = ready (c :: (seeds ++ known)) w := by
    apply Bool.eq_iff_iff.mpr
    have mem (z : Nat) : z ∈ seeds ++ c :: known ↔ z ∈ c :: (seeds ++ known) := by
      simp only [List.mem_append,List.mem_cons]
      tauto
    simp only [ready_iff,mem]
  rw [same,cons_ready,Nat.testBit_or,Bool.or_eq_true,correct]

private def wordSet : List Nat → Nat
  | [] => 0
  | v :: vs => (1 <<< v) ||| wordSet vs

private def explore (seeds : List Nat) (rs : List Menu) : Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, cache => rs.all fun r => cache.testBit r.goal
  | fuel+1, known, current, cache =>
    match choose current cache rs with
    | none => true
    | some r => r.candidates.any fun c =>
      cache.testBit c && !(seeds ++ known).contains c &&
        explore seeds rs fuel (c :: known) (current ||| (1 <<< c)) (cache ||| adds c (seeds ++ known))

private theorem explore_of_build {seeds known : List Nat} {rs : List Menu}
    {budget fuel current cache : Nat} (menu : ∀ r ∈ rs, menuValid known r = true)
    (correct : ∀ w, cache.testBit w = ready (seeds ++ known) w)
    (nd : known.Nodup) (room : budget ≤ known.length + fuel) (build : CanBuild seeds known budget) :
    explore seeds rs fuel known current cache = true := by
  induction fuel generalizing known current cache with
  | zero =>
    obtain ⟨used,sub,size,joins⟩ := build
    have same : known.toFinset = used := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd]; omega)
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨inList,_⟩ := Bool.and_eq_true_iff.mp (menu r hr)
    have hw := sub (List.mem_toFinset.mpr (List.contains_iff_mem.mp inList))
    obtain ⟨a,ha,b,hb,sa,sb,ab⟩ := joins _ hw
    rw [←same] at ha hb
    exact (correct _).trans ((ready_iff _ _).mpr ⟨a,by simpa using ha,b,by simpa using hb,sa,sb,ab⟩)
  | succ fuel ih =>
    simp only [explore]
    split
    · rfl
    · rename_i r picked
      obtain ⟨inside,missing⟩ := chosen picked
      obtain ⟨goal,cover⟩ := Bool.and_eq_true_iff.mp (menu r inside)
      obtain ⟨used,sub,size,joins⟩ := build
      obtain ⟨c,step,member,fresh⟩ := has_extension joins (sub (List.mem_toFinset.mpr (List.contains_iff_mem.mp goal))) ((correct _).symm.trans missing)
      obtain ⟨smaller,contained,makes⟩ := extension_details step
      have listed : c ∈ r.candidates := by
        have h := List.all_eq_true.mp cover c (List.mem_range.mpr smaller)
        simpa [contained] using h
      have off : c ∉ known := fun e => fresh (List.mem_append_right _ e)
      have nextMenu (m : Menu) (hm : m ∈ rs) : menuValid (c :: known) m = true := by
        obtain ⟨need,valid⟩ := Bool.and_eq_true_iff.mp (menu m hm)
        exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp need)),valid⟩
      have subset : (c :: known).toFinset ⊆ used := by simpa using Finset.insert_subset_iff.mpr ⟨member,sub⟩
      apply List.any_eq_true.mpr
      refine ⟨c,listed,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · simp [correct c,makes,fresh]
      · exact ih nextMenu (next_cache seeds known c cache correct) (List.nodup_cons.mpr ⟨off,nd⟩)
          (by simp; omega) ⟨used,subset,size,joins⟩

/-- An externally chosen menu speeds up refutations. Numerical hints affect only
which request is expanded first. Its inputs and exhaustive submask lists are
checked before a negative result can be used. -/
def rejection (seeds needed : List Nat) (budget : Nat) (rs : List Menu) : Bool :=
  rs.all (menuValid needed) &&
    !explore seeds rs (budget-needed.length) needed (wordSet (seeds++needed)) (pairs (seeds++needed))

theorem rejection_sound {seeds needed : List Nat} {budget : Nat} {rs : List Menu} (nd : needed.Nodup)
    (yes : rejection seeds needed budget rs = true) : ¬ CanBuild seeds needed budget := by
  obtain ⟨valid,no⟩ := Bool.and_eq_true_iff.mp yes
  intro build
  have check := explore_of_build (fuel := budget-needed.length) (current := wordSet (seeds++needed))
    (List.all_eq_true.mp valid) (pairs_bit _) nd (by omega) build
  simp [check] at no

def witness (seeds needed : List Nat) (budget : Nat) (words : List Nat) : Bool :=
  needed.all words.contains && decide (words.length ≤ budget) && words.all (ready (seeds ++ words))

theorem witness_sound {seeds needed : List Nat} {budget : Nat} {words : List Nat}
    (checked : witness seeds needed budget words = true) : CanBuild seeds needed budget := by
  obtain ⟨⟨sub,size⟩,good⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨used,inc,sz,joins⟩ := complete_at_leaf (of_decide_eq_true size) good
  exact ⟨used,fun _ h => inc (List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp sub _ (List.mem_toFinset.mp h)))),sz,joins⟩

theorem full_budget_iff {seeds needed : List Nat} {budget : Nat} (nd : needed.Nodup) :
    indexedSearch seeds budget (budget-needed.length) needed = true ↔ CanBuild seeds needed budget := by
  rw [indexedSearch_eq]
  exact ⟨build_of_search,search_of_build nd (by omega)⟩

/-- Repeated or reordered sources and requests describe the same synthesis problem. -/
theorem canBuild_congr {s s' k k' : List Nat} {b : Nat} (hs : s.toFinset = s'.toFinset)
    (hk : k.toFinset = k'.toFinset) : CanBuild s k b ↔ CanBuild s' k' b := by
  simp only [CanBuild,hs,hk]

def pivotOptions (seeds needed : List Nat) (w : Nat) : List Nat := extensions (seeds ++ needed) w

/-- Split a refutation at any unresolved required word. A realizable network
must introduce at least one of the listed intermediate unions. -/
theorem impossible_by_pivot {seeds needed options : List Nat} {w budget : Nat}
    (hw : w ∈ needed) (off : ready (seeds ++ needed) w = false)
    (cover : (pivotOptions seeds needed w).all options.contains = true)
    (bad : ∀ c ∈ options, ¬ CanBuild seeds (c :: needed) budget) : ¬ CanBuild seeds needed budget := by
  rintro ⟨used,sub,size,joins⟩
  obtain ⟨c,mem,inside,_⟩ := has_extension joins (sub (List.mem_toFinset.mpr hw)) off
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp cover c mem)
  exact bad c listed ⟨used,by simpa using Finset.insert_subset_iff.mpr ⟨inside,sub⟩,size,joins⟩

#print axioms canBuild_congr
#print axioms impossible_by_pivot

#print axioms rejection_sound
#print axioms witness_sound

#print axioms indexedSearch_eq

#print axioms check_iff
end PEqualNP.OrGateSynthesis
