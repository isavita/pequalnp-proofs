import PaidCheck
import IndexedCases

namespace PaidCircuit
open SynthesisBounds TableRestriction

abbrev Blocks (α : Type) := List (List α)

def valuesOf (symbols : Blocks Nat) (width word : Nat) : BudgetState :=
  (word % 16,word / 16 % 16,(digits width (word / 256 % 16) (word / 4096)).map
    (fun i => (lookupBlock symbols i).getD 0))

def payLeaf (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index code : Nat) (p : BudgetState) : Bool :=
  let i := code/3
  if code%3 = 0 then
    match lookupBlock tickets i with
    | some v => decide p.2.2.Nodup && tally v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0
    | none => false
  else if code%3 = 1 then
    match lookupBlock drops i with
    | some rows => dropCheck t p rows
    | none => false
  else
    match lookupBlock headers i with
    | some word => decide (i < index) && (valuesOf symbols width word == p)
    | none => false

def dualAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => f a b && dualAll f as bs
  | _,_ => false

lemma dualAll_mem {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β}
    (ok : dualAll f as bs = true) {b : β} (hb : b ∈ bs) : ∃ a, f a b = true := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [dualAll]
  | cons a as ih =>
    cases bs with
    | nil => simp at hb
    | cons b' bs =>
      simp only [dualAll,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hb with rfl | tail
      · exact ⟨a,ok.1⟩
      · exact ih ok.2 tail

def nodeCheck (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index header : Nat) (tags : List Nat) : Bool :=
  let p := valuesOf symbols width header
  decide (p.2.2.Pairwise (· < ·)) && !p.2.2.contains t &&
    dualAll (payLeaf t symbols headers drops width tickets index) tags (successors t p)

lemma node_sound {t width index head : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {tags : List Nat} (ready : ∀ b ∈ tickets, ∀ v ∈ b, ValidTicket full64 t v)
    (previous : ∀ j < index, ∀ h, lookupBlock headers j = some h → Excludes t (valuesOf symbols width h))
    (ok : nodeCheck t symbols headers drops width tickets index head tags = true) :
    Excludes t (valuesOf symbols width head) := by
  simp only [nodeCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  apply complete ok.1.1 (by simpa using ok.1.2)
  intro p hp
  obtain ⟨code,h⟩ := dualAll_mem ok.2 hp
  unfold payLeaf at h
  dsimp only at h
  split at h
  · next isTicket =>
      cases hi : lookupBlock tickets (code / 3) with
      | none => simp [hi] at h
      | some v =>
        rw [hi] at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨b,hb,hv⟩ := fromBlock hi
        exact excludes_ticket h.1 (ready _ hb _ hv) h.2
  · split at h
    · cases hi : lookupBlock drops (code/3) with
      | none => simp [hi] at h
      | some w => exact drop_sound (by simpa [hi] using h)
    · cases hi : lookupBlock headers (code/3) with
      | none => simp [hi] at h
      | some w =>
        simp only [hi,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
        exact h.2 ▸ previous _ h.1 _ hi

def tableTest (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (getTags : Nat → List Nat) (i : Nat) : Bool :=
  match lookupBlock headers i with
  | none => false
  | some head => nodeCheck t symbols headers drops width tickets i head (getTags i)

lemma table_sound {t width size : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {getTags : Nat → List Nat} (ready : ∀ b ∈ tickets, ∀ v ∈ b, ValidTicket full64 t v)
    (checked : ∀ i < size, tableTest t symbols headers drops width tickets getTags i = true) :
    ∀ i < size, ∀ h, lookupBlock headers i = some h → Excludes t (valuesOf symbols width h) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi h hx
    have ok := checked i hi
    rw [tableTest,hx] at ok
    exact node_sound ready (fun j hj => ih j hj (hj.trans hi)) ok

end PaidCircuit
