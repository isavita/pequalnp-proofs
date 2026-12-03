import PaletteCases

namespace TableRestriction

open SynthesisBounds

abbrev ProofJob := Nat × Nat × Nat
abbrev Codebook := Nat × Nat × Nat × List (List (Nat × Nat))

def unpack (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => if v ≤ 1 then [] else (v % 2^bits) :: unpack bits n (v >>> bits)

def jobBoundary (Z budget : Nat) (roots : List (List Nat)) (j : ProofJob) : Boundary :=
  let steps := unpack 12 12 (j.1 >>> 6)
  (budget - steps.length, descend Z (startAt (roots.getD (j.1 % 64) [])) steps)

def jobAt (jobs : List (List ProofJob)) (i : Nat) : ProofJob :=
  (lookupBlock jobs i).getD (64,1,1)

def packetWords (g : Codebook) (j : ProofJob) : List Nat :=
  decoded g.1 g.2.1 g.2.2.2 (unpack g.2.2.1 4096 j.2.2)

def finishedJob (Z tab budget : Nat) (roots : List (List Nat)) (bs : List (List Ticket))
    (g : Codebook) (jobs : List (List ProofJob)) (i : Nat) : Bool :=
  let item := jobAt jobs i
  let pos := jobBoundary Z budget roots item
  let refs := unpack 16 4096 item.2.1
  refs.all (fun j => decide (j < i)) &&
    decide (paletteRun Z tab bs (refs.map (fun j => jobBoundary Z budget roots (jobAt jobs j)))
      pos.1 pos.2 (packetWords g item) = some [])

lemma checkedJobs {Z tab budget : Nat} {roots : List (List Nat)} {bs : List (List Ticket)}
    {g : Codebook} {jobs : List (List ProofJob)} {last : Nat} (hz : Z ≤ full64)
    (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (good : ∀ i < last, finishedJob Z tab budget roots bs g jobs i = true) :
    ∀ i < last, excluded Z tab (jobBoundary Z budget roots (jobAt jobs i)).1
      (jobBoundary Z budget roots (jobAt jobs i)).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have data := good i hi
    simp only [finishedJob, Bool.and_eq_true, decide_eq_true_eq] at data
    apply palette_sound hz hr _ _ _ _ [] data.2
    intro p hp
    obtain ⟨j,hm,rfl⟩ := List.mem_map.mp hp
    have lt : j < i := of_decide_eq_true (List.all_eq_true.mp data.1 _ hm)
    exact ih j lt (Nat.lt_trans lt hi)

def SectionOK (f : Nat → Bool) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => f i = true ∧ SectionOK f (i+1) k

lemma sectionResult {f : Nat → Bool} {k i : Nat} (h : SectionOK f i k) :
    ∀ j, i ≤ j → j < i+k → f j = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    intro j lo hi
    by_cases eq : j = i
    · subst j
      exact h.1
    · exact ih h.2 j (by omega) (by omega)

lemma sectionAppend {f : Nat → Bool} {i a b : Nat} (h : SectionOK f i a)
    (rest : SectionOK f (i+a) b) : SectionOK f i (a+b) := by
  induction a generalizing i with
  | zero => simpa using rest
  | succ a ih =>
    rw [Nat.succ_add]
    exact ⟨h.1,ih h.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest)⟩

lemma fromSections {Z tab budget : Nat} {roots : List (List Nat)} {bs : List (List Ticket)}
    {g : Codebook} {jobs : List (List ProofJob)} {last : Nat} (hz : Z ≤ full64)
    (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (good : SectionOK (finishedJob Z tab budget roots bs g jobs) 0 last) :
    ∀ i < last, excluded Z tab (jobBoundary Z budget roots (jobAt jobs i)).1
      (jobBoundary Z budget roots (jobAt jobs i)).2 := by
  apply checkedJobs hz hr
  intro i h
  exact sectionResult good i (Nat.zero_le _) (by simpa using h)

end TableRestriction

