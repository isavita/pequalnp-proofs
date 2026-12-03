import CompactCases

namespace TableRestriction

open SynthesisBounds

def selectTickets (bs : List (List Ticket)) (ids : List Nat) : List Ticket :=
  ids.filterMap (lookupBlock bs)

def unpaid (rs : List Ticket) (k : Nat) (ps : List Position) : List Position :=
  ps.filter fun p => !(rs.any (pays k p))

def packet (Z tab k : Nat) (bs : List (List Ticket)) (ports : List Boundary)
    (split : Position → List Nat → List Nat → Option (List Nat)) (p : Position) :
    List Nat → Option (List Nat)
  | 0 :: n :: tags =>
    if p.1 = [normZ true Z tab] then none else split p (tags.take n) (tags.drop n)
  | 1 :: i :: tags => if ports[i]? = some (k,p) then some tags else none
  | (i+3) :: tags => do
    let v ← lookupBlock bs i
    if pays k p v then some tags else none
  | _ => none

lemma packet_sound {Z tab k : Nat} {bs : List (List Ticket)} {ports : List Boundary} {split}
    (hz : Z ≤ full64) (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (hp : ∀ q ∈ ports, excluded Z tab q.1 q.2)
    (hs : ∀ p ids a b, p.1 ≠ [normZ true Z tab] → split p ids a = some b → excluded Z tab k p)
    (p : Position) (pre post : List Nat) (h : packet Z tab k bs ports split p pre = some post) :
    excluded Z tab k p := by
  cases pre with
  | nil => simp [packet] at h
  | cons t tail =>
    rcases t with _ | t
    · cases tail with
      | nil => simp [packet] at h
      | cons n rest =>
        by_cases hn : p.1 = [normZ true Z tab]
        · simp [packet,hn] at h
        · exact hs p _ _ _ hn (by simpa [packet,hn] using h)
    · rcases t with _ | t
      · cases tail with
        | nil => simp [packet] at h
        | cons i rest =>
          by_cases ej : ports[i]? = some (k,p)
          · exact hp _ (List.mem_of_getElem? ej)
          · simp [packet,ej] at h
      · rcases t with _ | i
        · simp [packet] at h
        · cases e : lookupBlock bs i with
          | none => simp [packet,e] at h
          | some v =>
            by_cases yes : pays k p v = true
            · obtain ⟨b,hb,hv⟩ := fromBlock e
              exact paid hz (hr _ hb _ hv) yes
            · simp [packet,e,yes] at h

def paletteRun (Z tab : Nat) (bs : List (List Ticket)) (ports : List Boundary) :
    Nat → Position → List Nat → Option (List Nat)
  | 0 => packet Z tab 0 bs ports (fun _ _ tags => some tags)
  | k+1 => packet Z tab (k+1) bs ports (fun p ids tags =>
    let remain := unpaid (selectTickets bs ids) k (vectorNext Z tab k p)
    checkChildren (paletteRun Z tab bs ports k) remain tags)

lemma palette_sound {Z tab : Nat} {bs : List (List Ticket)} {ports : List Boundary} (hz : Z ≤ full64)
    (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (hp : ∀ q ∈ ports, excluded Z tab q.1 q.2) (k : Nat) (p : Position) (pre post : List Nat)
    (h : paletteRun Z tab bs ports k p pre = some post) : excluded Z tab k p := by
  induction k generalizing p pre post with
  | zero =>
    apply packet_sound hz hr hp _ p pre post h
    intro p _ _ _ hn _
    rcases p with ⟨s,o,a,b,d⟩
    intro path size ok
    have e : path = [] := List.length_eq_zero_iff.mp (by omega)
    subst path
    exact hn ok
  | succ k ih =>
    apply packet_sound hz hr hp _ p pre post h
    intro p ids ts tail hn good
    apply vector_complete hz hn
    intro child hc
    by_cases can : (selectTickets bs ids).any (pays k child) = true
    · obtain ⟨v,hm,hv⟩ := List.any_eq_true.mp can
      obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp hm
      obtain ⟨b,hb,hvalid⟩ := fromBlock hit
      exact paid hz (hr _ hb _ hvalid) hv
    · have hm : child ∈ unpaid (selectTickets bs ids) k (vectorNext Z tab k p) :=
        List.mem_filter.mpr ⟨hc,by simpa using can⟩
      obtain ⟨a,b,e⟩ := checkedChild good hm
      exact ih child a b e

def ticketBlocks (v : List (List Descriptor)) : List (List Ticket) := v.map (List.map ticket)

def prepared (Z tab : Nat) (prices : List (Nat × Nat)) (ds : List (List Descriptor)) : Bool :=
  ds.all fun block => block.all fun v => basicTicket Z tab v && prices.contains (v.1,v.2.1)

lemma prepare_all {Z tab : Nat} {prices : List (Nat × Nat)} {ds : List (List Descriptor)}
    (hs : ∀ r ∈ prices, LowU true r.1 tab r.2) (test : prepared Z tab prices ds = true) :
    ∀ b ∈ ticketBlocks ds, ∀ t ∈ b, ValidTicket Z tab t := by
  intro b hb t ht
  obtain ⟨part,hm,rfl⟩ := List.mem_map.mp hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  have valid := List.all_eq_true.mp (List.all_eq_true.mp test _ hm) _ hv
  simp only [Bool.and_eq_true] at valid
  exact ticket_valid valid.1 (hs _ (List.contains_iff_mem.mp valid.2))

def portsReady (Z tab : Nat) : List Boundary → Prop
  | [] => True
  | p::ps => excluded Z tab p.1 p.2 ∧ portsReady Z tab ps

lemma port_at {Z tab : Nat} {ps : List Boundary} (h : portsReady Z tab ps) :
    ∀ p ∈ ps, excluded Z tab p.1 p.2 := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact h.1
    · exact ih h.2 p hm

def digits (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x % 2^bits) :: digits bits n (x >>> bits)

def descend (Z : Nat) : Position → List Nat → Position
  | p, [] => p
  | p, code::tail => descend Z (stepNumber Z p code) tail

def expandSymbols (first : Nat) (rules : List (List (Nat × Nat))) : Nat → Nat → List Nat → List Nat
  | 0, sym, tail => sym :: tail
  | d+1, sym, tail =>
    if sym < first then sym :: tail else
      match lookupBlock rules (sym-first) with
      | some (a,b) => expandSymbols first rules d a (expandSymbols first rules d b tail)
      | none => sym :: tail

def decoded (first depth : Nat) (rules : List (List (Nat × Nat))) (words : List Nat) : List Nat :=
  words.foldr (expandSymbols first rules depth) []

end TableRestriction

