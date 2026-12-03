import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15.Signed

variable {α : Type} [DecidableEq α]

/-- Allocates binary and unary operations separately in a live trace. -/
inductive Runs (B : α → α → Finset α) (U : α → Finset α) (goal : α) : ℕ → ℕ → Finset α → Prop
  | done : Runs B U goal 0 0 {goal}
  | binary {b u : ℕ} {x y z : α} {rest : Finset α} : x ≠ y → z ∈ B x y →
      z ∉ insert x (insert y rest) → Runs B U goal b u (insert z rest) →
      Runs B U goal (b + 1) u (insert x (insert y rest))
  | unary {b u : ℕ} {x z : α} {rest : Finset α} : z ∈ U x → z ∉ insert x rest →
      Runs B U goal b u (insert z rest) → Runs B U goal b (u + 1) (insert x rest)

variable {B : α → α → Finset α} {U : α → Finset α} {target : α}

theorem of_liveTrace {nu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace B U target nu zs s) :
    ∃ b u, b + u = zs.length ∧ u ≤ nu ∧ Runs B U target b u s := by
  induction zs generalizing nu s with
  | nil =>
    rw [show s = {target} from h]
    exact ⟨0, 0, rfl, Nat.zero_le _, .done⟩
  | cons z zs ih =>
    rcases h with ⟨_, op, ⟨inputs, rest, legal, fresh, before, rfl⟩, tail⟩
    cases op
    · obtain ⟨x, y, diff, rfl, hz⟩ := legal
      have eq : s = insert x (insert y rest) := by simpa using before
      obtain ⟨b,u, length, bound, t⟩ := ih tail
      exact ⟨b+1, u, by simp; omega, bound, eq ▸ Runs.binary diff hz (eq ▸ fresh) t⟩
    · obtain ⟨x, rfl, hz⟩ := legal
      have eq : s = insert x rest := by simpa using before
      obtain ⟨remaining, spend, tail⟩ := tail
      obtain ⟨b,u, length, bound, t⟩ := ih tail
      exact ⟨b, u+1, by simp; omega, by omega, eq ▸ Runs.unary hz (eq ▸ fresh) t⟩

theorem binary_card {b u : ℕ} {s : Finset α} (h : Runs B U target b u s) : s.card ≤ b+1 := by
  induction h with
  | done => simp
  | @binary n m x y z r _ _ fresh _ ih =>
    have hz : z ∉ r := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem hz] at ih
    have := Finset.card_insert_le x (insert y r)
    have := Finset.card_insert_le y r
    omega
  | @unary n m x z r _ fresh _ ih =>
    have hz : z ∉ r := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem hz] at ih
    exact (Finset.card_insert_le x r).trans ih

theorem mono_of_zero {b u : ℕ} {s : Finset α} (h : Runs B U target b u s) (zero : u = 0) :
    build B U target b 0 s := by
  induction h with
  | done => simp [build]
  | @binary n m x y z r diff hz fresh tail ih =>
    refine Or.inr (Or.inl ⟨x, by simp, y, by simp, diff, z, hz, build_subset (ih zero) ?_⟩)
    intro w hw
    simp only [Finset.mem_insert] at hw ⊢
    tauto
  | unary _ _ _ _ => omega

/-- A formula with disjoint binary branches may use unary gates. -/
inductive Tree (B : α → α → Finset α) (U : α → Finset α) : Finset α → α → Prop
  | leaf (x : α) : Tree B U {x} x
  | binary {l r : Finset α} {x y z : α} : Tree B U l x → Tree B U r y →
      Disjoint l r → z ∈ B x y → Tree B U (l ∪ r) z
  | unary {s : Finset α} {x z : α} : Tree B U s x → z ∈ U x → Tree B U s z

private def sub (z : α) (replacement support : Finset α) : Finset α :=
  if z ∈ support then replacement ∪ support.erase z else support

private lemma mem_sub {z w : α} {a s : Finset α} :
    w ∈ sub z a s ↔ (w ∈ s ∧ w ≠ z) ∨ (z ∈ s ∧ w ∈ a) := by
  by_cases h : z ∈ s <;> simp [sub,h] <;> grind

private lemma sub_union {z : α} {a l r : Finset α} :
    sub z a (l ∪ r) = sub z a l ∪ sub z a r := by
  ext w
  simp only [mem_sub,Finset.mem_union]
  tauto

private lemma graft {s a : Finset α} {x z : α} (t : Tree B U s x) (replacement : Tree B U a z)
    (fresh : Disjoint a s) : Tree B U (sub z a s) x := by
  induction t with
  | leaf w =>
    by_cases eq : z = w
    · subst w; simpa [sub] using replacement
    · simpa [sub,eq] using (Tree.leaf (B := B) (U := U) w)
  | @binary l r p q w left right div hop ihl ihr =>
    rw [sub_union]
    have ⟨fl,fr⟩ := Finset.disjoint_union_right.mp fresh
    apply Tree.binary (ihl fl) (ihr fr) _ hop
    rw [Finset.disjoint_left] at div fl fr ⊢
    intro v hl hr
    rw [mem_sub] at hl hr
    grind
  | unary child hop ih => exact Tree.unary (ih fresh) hop

theorem tree_of_tight {b u : ℕ} {s : Finset α} (h : Runs B U target b u s) (bound : s.card = b+1) :
    Tree B U s target := by
  induction h with
  | done => exact .leaf _
  | @binary n m x y z r diff hz fresh tail ih =>
    have zr : z ∉ r := fun h => fresh (by simp [h])
    have prev := binary_card tail
    rw [Finset.card_insert_of_notMem zr] at prev
    have cardY := Finset.card_insert_le y r
    have cardX := Finset.card_insert_le x (insert y r)
    have filled : (insert z r).card = n+1 := by rw [Finset.card_insert_of_notMem zr]; omega
    have hx : x ∉ insert y r := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at bound; omega
    have hy : y ∉ r := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at bound
      have := Finset.card_insert_le x r; omega
    have xz : x ≠ z := fun eq => fresh (eq ▸ Finset.mem_insert_self x _)
    have yz : y ≠ z := fun eq => fresh (by simp [eq])
    have xr : x ∉ r := fun hm => hx (by simp [hm])
    have add : Tree B U ({x,y} : Finset α) z := by
      simpa using Tree.binary (.leaf x) (.leaf y) (show Disjoint ({x} : Finset α) {y} by simpa using diff) hz
    have disj : Disjoint ({x,y} : Finset α) (insert z r) := by simp [Ne.symm xz,Ne.symm yz,xr,hy]
    have ext := graft (ih filled) add disj
    simpa [sub,Finset.erase_insert zr] using ext
  | @unary n m x z r hz fresh tail ih =>
    have zr : z ∉ r := fun h => fresh (by simp [h])
    have prev := binary_card tail
    rw [Finset.card_insert_of_notMem zr] at prev
    have xcard := Finset.card_insert_le x r
    have filled : (insert z r).card = n+1 := by rw [Finset.card_insert_of_notMem zr]; omega
    have xr : x ∉ r := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at bound; omega
    have xz : x ≠ z := fun eq => fresh (eq ▸ Finset.mem_insert_self x _)
    have add : Tree B U {x} z := .unary (.leaf x) hz
    have ext := graft (ih filled) add (show Disjoint ({x} : Finset α) (insert z r) by simp [xz,xr])
    simpa [sub,Finset.erase_insert zr] using ext

/-- When a negation is necessary, one gate per live input is a read-once budget. -/
theorem tree_if_negation_required {k nu : ℕ} {s : Finset α} {zs : List α}
    (trace : liveTrace B U target nu zs s) (length : zs.length ≤ k) (tight : s.card = k)
    (requires : ¬ build B U target k 0 s) : Tree B U s target := by
  obtain ⟨b,u,h,_,run⟩ := of_liveTrace trace
  have uc : u ≠ 0 := by
    intro hu
    apply requires
    exact build_mono (mono_of_zero run hu) (by omega)
  have card := binary_card run
  apply tree_of_tight run
  omega

end PEqualNP.Outside.V_meta_124687__k15.Signed
