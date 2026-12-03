import VectorNext

namespace TableRestriction

open SynthesisBounds

abbrev Ticket := Nat × Nat × Nat × List Nat
abbrev Descriptor := Nat × Nat × List Nat
abbrev Boundary := Nat × Position

def ticket (v : Descriptor) : Ticket :=
  let base := varsOf true v.1
  let setup := decodeSetup v.1 base v.2.2
  (v.1, v.2.1, setup.length, prefixPool v.1 base setup)

def basicTicket (Z tab : Nat) (v : Descriptor) : Bool :=
  let base := varsOf true v.1
  let setup := decodeSetup v.1 base v.2.2
  decide (v.1 ≤ full64) && (v.1 &&& Z == v.1) && !trivW true v.1 tab && prefixOK v.1 base setup

def ValidTicket (Z tab : Nat) (v : Ticket) : Prop :=
  v.1 ≤ full64 ∧ v.1 &&& Z = v.1 ∧ !trivW true v.1 tab = true ∧ LowU true v.1 tab v.2.1 ∧
  ∃ setup, prefixOK v.1 (varsOf true v.1) setup = true ∧ setup.length = v.2.2.1 ∧
    prefixPool v.1 (varsOf true v.1) setup = v.2.2.2

lemma ticket_valid {Z tab : Nat} {v : Descriptor}
    (basic : basicTicket Z tab v = true) (floor : LowU true v.1 tab v.2.1) :
    ValidTicket Z tab (ticket v) := by
  simp only [basicTicket, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at basic
  exact ⟨basic.1.1.1,basic.1.1.2,basic.1.2,floor,_,basic.2,rfl,rfl⟩

def tally (small : Nat) (pool : List Nat) (charge lower : Nat) : List Nat → Nat → Bool
  | [], lost => Nat.blt charge (lower + lost)
  | w :: ws, lost =>
    if trivW true small w then tally small pool charge lower ws (lost+1)
    else pool.contains (normZ true small w) && tally small pool charge lower ws lost

lemma tally_sound {small : Nat} {pool : List Nat} {charge lower : Nat} {ws : List Nat} {lost : Nat}
    (ok : tally small pool charge lower ws lost = true) :
    ws.all (fun w => trivW true small w || pool.contains (normZ true small w)) = true ∧
    charge < lower + lost + zCount ws small := by
  induction ws generalizing lost with
  | nil => simpa [tally,zCount,Nat.blt_eq] using ok
  | cons w ws ih =>
    cases hc : trivW true small w <;> simp only [tally, hc, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at ok
    · obtain ⟨holds, size⟩ := ih ok.2
      exact ⟨by simpa [List.all_cons, hc] using And.intro ok.1 holds,
        by simpa [zCount, List.filter_cons, hc] using size⟩
    · obtain ⟨holds, size⟩ := ih ok
      exact ⟨by simpa [List.all_cons, hc] using holds,
        by simpa [zCount,List.filter_cons,hc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
          using size⟩

def pays (k : Nat) (p : Position) (v : Ticket) : Bool :=
  tally v.1 v.2.2.2 (k + v.2.2.1) v.2.1 p.1 0

lemma paid {Z tab k : Nat} {p : Position} {v : Ticket} (hz : Z ≤ full64)
    (hv : ValidTicket Z tab v) (hs : pays k p v = true) : excluded Z tab k p := by
  obtain ⟨s,o,a,b,d⟩ := p
  rcases hv with ⟨hZ,sub,proper,price,ix,check,count,pool⟩
  obtain ⟨cover,bound⟩ := tally_sound hs
  apply lift_restriction hz hZ sub proper price check
  · simpa only [pool] using cover
  · simpa only [count, Nat.add_zero] using bound

def lookupBlock {α : Type} (blocks : List (List α)) (i : Nat) : Option α := do
  let b ← blocks[i/16]?
  b[i%16]?

lemma fromBlock {α : Type} {blocks : List (List α)} {i : Nat} {a : α}
    (h : lookupBlock blocks i = some a) : ∃ b ∈ blocks, a ∈ b := by
  unfold lookupBlock at h
  cases hb : blocks[i/16]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    exact ⟨b,List.mem_of_getElem? hb,List.mem_of_getElem? h⟩

def checkChildren {α : Type} (f : α → List Nat → Option (List Nat)) :
    List α → List Nat → Option (List Nat)
  | [], tags => some tags
  | x :: xs, tags => (f x tags).bind (checkChildren f xs)

lemma checkedChild {α : Type} {f : α → List Nat → Option (List Nat)} {xs : List α} {pre post : List Nat}
    (h : checkChildren f xs pre = some post) {v : α} (hv : v ∈ xs) :
    ∃ a b, f v a = some b := by
  induction xs generalizing pre with
  | nil => simp at hv
  | cons x xs ih =>
    rw [checkChildren] at h
    cases hx : f x pre with
    | none => simp [hx] at h
    | some tail =>
      simp only [hx, Option.bind_some] at h
      rcases List.mem_cons.mp hv with rfl | hm
      · exact ⟨_,_,hx⟩
      · exact ih h hm

def runCases (Z tab : Nat) (bs : List (List Ticket)) (ports : List Boundary) :
    Nat → Position → List Nat → Option (List Nat)
  | k, p, [] => none
  | k, p, 0 :: tail =>
    if p.1 = [normZ true Z tab] then none else
      match k with
      | 0 => some tail
      | m+1 => checkChildren (runCases Z tab bs ports m) (vectorNext Z tab m p) tail
  | k, p, 1 :: i :: tail => if ports[i]? = some (k,p) then some tail else none
  | _, _, [1] => none
  | k, p, (i+2) :: tail => do
    let v ← lookupBlock bs i
    if pays k p v then some tail else none

lemma run_sound {Z tab : Nat} {bs : List (List Ticket)} {ports : List Boundary} (hz : Z ≤ full64)
    (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (hp : ∀ q ∈ ports, excluded Z tab q.1 q.2) (k : Nat) (p : Position) (pre post : List Nat)
    (h : runCases Z tab bs ports k p pre = some post) : excluded Z tab k p := by
  induction k generalizing p pre post with
  | zero =>
    cases pre with
    | nil => simp [runCases] at h
    | cons t tail =>
      rcases t with _ | t
      · by_cases hn : p.1 = [normZ true Z tab]
        · simp [runCases,hn] at h
        · rcases p with ⟨s,o,a,b,d⟩
          intro path size ok
          have e : path = [] := List.length_eq_zero_iff.mp (by omega)
          subst path
          exact hn ok
      · rcases t with _ | i
        · cases tail with
          | nil => simp [runCases] at h
          | cons j rest =>
            by_cases ej : ports[j]? = some (0,p)
            · exact hp _ (List.mem_of_getElem? ej)
            · simp [runCases,ej] at h
        · cases e : lookupBlock bs i with
          | none => simp [runCases,e] at h
          | some v =>
            by_cases yes : pays 0 p v = true
            · obtain ⟨b,hb,hv⟩ := fromBlock e
              exact paid hz (hr _ hb _ hv) yes
            · simp [runCases,e,yes] at h
  | succ m ih =>
    cases pre with
    | nil => simp [runCases] at h
    | cons t tail =>
      rcases t with _ | t
      · by_cases hn : p.1 = [normZ true Z tab]
        · simp [runCases,hn] at h
        · apply vector_complete hz hn
          simp only [runCases,hn,ite_false] at h
          intro q hq
          obtain ⟨a,b,e⟩ := checkedChild h hq
          exact ih q a b e
      · rcases t with _ | i
        · cases tail with
          | nil => simp [runCases] at h
          | cons j rest =>
            by_cases ej : ports[j]? = some (m+1,p)
            · exact hp _ (List.mem_of_getElem? ej)
            · simp [runCases,ej] at h
        · cases e : lookupBlock bs i with
          | none => simp [runCases,e] at h
          | some v =>
            by_cases yes : pays (m+1) p v = true
            · obtain ⟨b,hb,hv⟩ := fromBlock e
              exact paid hz (hr _ hb _ hv) yes
            · simp [runCases,e,yes] at h

end TableRestriction

