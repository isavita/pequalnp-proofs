import PaidInterface

namespace SixInput128114.Certificates

open SynthesisBounds TableRestriction PaidCircuit

abbrev Grid := List (List (List (List Nat)))

def wordAt (grid : Grid) (i : Nat) : Nat :=
  let top := grid.getD (i / 4096) []
  let middle := top.getD (i / 256 % 16) []
  let bottom := middle.getD (i / 16 % 16) []
  bottom.getD (i % 16) 0

def priceOf (tab : Grid) (i : Nat) : Nat × Nat :=
  let w := wordAt tab i
  (w >>> 4,w%16)

def descriptor (prices : Nat → Nat × Nat) (code : Nat) : Descriptor :=
  let p := prices (code%1024)
  (p.1,p.2,unpack 12 12 ((code >>> 10)+1))

def checkEntry (t limit : Nat) (prices : Nat → Nat × Nat) (code : Nat) : Bool :=
  decide (code%1024 < limit) && basicTicket full64 t (descriptor prices code)

lemma entrySound {t limit code} {prices : Nat → Nat × Nat}
    (known : ∀ i < limit, LowU true (prices i).1 t (prices i).2)
    (ok : checkEntry t limit prices code = true) : ValidTicket full64 t (ticket (descriptor prices code)) := by
  simp only [checkEntry,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ticket_valid ok.2 (known _ ok.1)

def state (symbols : Nat → Nat) (width head : Nat) : BudgetState :=
  (head % 16,head / 16 % 16,(digits width (head / 256 % 16) (head / 4096)).map symbols)

def acceptChild (t index count : Nat) (heads : Nat → BudgetState) (drops : Nat → Nat)
    (tickets : Nat → Ticket) (code : Nat) (p : BudgetState) : Bool :=
  let i := code/3
  if code%3 = 0 then
    let v := tickets i
    decide (i < count) && decide p.2.2.Nodup && tally v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0
  else if code%3 = 1 then dropCheck t p (drops i)
  else decide (i < index) && (heads i == p)

lemma childSound {t index count code} {heads : Nat → BudgetState} {drops : Nat → Nat}
    {tickets : Nat → Ticket} {p : BudgetState}
    (good : ∀ i < count, ValidTicket full64 t (tickets i))
    (previous : ∀ j < index, Excludes t (heads j))
    (ok : acceptChild t index count heads drops tickets code p = true) : Excludes t p := by
  unfold acceptChild at ok
  dsimp only at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact excludes_ticket ok.1.2 (good _ ok.1.1) ok.2
  · split at ok
    · exact drop_sound ok
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      exact ok.2 ▸ previous _ ok.1

def nodeTest (t count : Nat) (heads : Nat → BudgetState) (drops : Nat → Nat)
    (tickets : Nat → Ticket) (codes : Nat → List Nat) (i : Nat) : Bool :=
  let p := heads i
  decide (p.2.2.Pairwise (· < ·)) && !p.2.2.contains t &&
    dualAll (acceptChild t i count heads drops tickets) (codes i) (successors t p)

lemma tableSound {t count size} {heads : Nat → BudgetState} {drops : Nat → Nat}
    {tickets : Nat → Ticket} {codes : Nat → List Nat}
    (good : ∀ i < count, ValidTicket full64 t (tickets i))
    (all : ∀ i < size, nodeTest t count heads drops tickets codes i = true) :
    ∀ i < size, Excludes t (heads i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have ok := all i hi
    simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    apply complete ok.1.1 (by simpa using ok.1.2)
    intro p hp
    obtain ⟨code,h⟩ := dualAll_mem ok.2 hp
    exact childSound good (fun j hj => ih j hj (hj.trans hi)) h

end SixInput128114.Certificates
