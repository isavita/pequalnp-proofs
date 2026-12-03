import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15.Tight

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

inductive Tree (B : α → α → Finset α) : Finset α → α → Prop
  | leaf (x : α) : Tree B {x} x
  | node {l r : Finset α} {a b z : α} : Tree B l a → Tree B r b →
      Disjoint l r → z ∈ B a b → Tree B (l ∪ r) z

def substSet (z a b : α) (s : Finset α) : Finset α :=
  if z ∈ s then insert a (insert b (s.erase z)) else s

theorem subst_mem {z a b u : α} {s : Finset α} :
    u ∈ substSet z a b s ↔ (u ∈ s ∧ u ≠ z) ∨ (z ∈ s ∧ (u = a ∨ u = b)) := by
  by_cases hz : z ∈ s <;> simp [substSet, hz] <;> grind

theorem subst_union {z a b : α} {s t : Finset α} :
    substSet z a b (s ∪ t) = substSet z a b s ∪ substSet z a b t := by
  ext x
  simp only [subst_mem, Finset.mem_union]
  grind

theorem subset_children {s t v : Finset α} (h : s ∪ t ⊆ v) : s ⊆ v ∧ t ⊆ v := by
  exact ⟨(Finset.subset_union_left.trans h), (Finset.subset_union_right.trans h)⟩

theorem subst_disjoint {s t : Finset α} {z a b : α} (hd : Disjoint s t)
    (ha : a ∉ s ∪ t) (hb : b ∉ s ∪ t) :
    Disjoint (substSet z a b s) (substSet z a b t) := by
  rw [Finset.disjoint_left] at hd ⊢
  simp only [Finset.mem_union, not_or] at ha hb
  intro x hx hy
  rw [subst_mem] at hx hy
  grind

theorem graft {B : α → α → Finset α} {z a b : α} (hab : a ≠ b) (hg : z ∈ B a b)
    {s : Finset α} {y : α} (t : Tree B s y) (ha : a ∉ s) (hb : b ∉ s) :
    Tree B (substSet z a b s) y := by
  induction t with
  | leaf x =>
    by_cases hx : z = x
    · subst x
      have ht := Tree.node (Tree.leaf (B := B) a) (Tree.leaf (B := B) b)
        (show Disjoint ({a} : Finset α) {b} by simpa using hab) hg
      simpa [substSet] using ht
    · simpa [substSet, hx] using (Tree.leaf (B := B) x)
  | node tl tr hd hop ihl ihr =>
    rw [subst_union]
    have hu := subst_disjoint (z := z) hd ha hb
    simp only [Finset.mem_union, not_or] at ha hb
    exact .node (ihl ha.1 hb.1) (ihr ha.2 hb.2) hu hop

theorem tree_of_live {B : α → α → Finset α} {U : α → Finset α} {goal : α}
    {k : ℕ} {s : Finset α} (h : live B U goal k s) (hc : s.card = k + 1) : Tree B s goal := by
  induction k generalizing s with
  | zero =>
    change s = {goal} at h
    simpa [h] using (Tree.leaf (B := B) goal)
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, hab, z, hz, hout, r, rfl, tail⟩ |
      ⟨a, _, z, _, hout, r, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzr : z ∉ r := fun hh => hout (by simp [hh])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b r)
      have h2 := Finset.card_insert_le b r
      have hr : (insert z r).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have ha : a ∉ insert b r := by
        intro ha
        rw [Finset.insert_eq_of_mem ha] at hc
        omega
      have hb : b ∉ r := by
        intro hb
        rw [Finset.insert_eq_of_mem hb] at hc
        have h3 := Finset.card_insert_le a r
        omega
      have haz : a ≠ z := by rintro rfl; exact hout (by simp)
      have hbz : b ≠ z := by rintro rfl; exact hout (by simp)
      have har : a ∉ r := fun hh => ha (by simp [hh])
      have ht' := graft hab hz (ih tail hr) (by simp [haz, har]) (by simp [hbz, hb])
      simpa [substSet, Finset.erase_insert hzr] using ht'
    · have hzr : z ∉ r := fun hh => hout (by simp [hh])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a r
      omega

structure Tiles (s : Finset ℕ) (z : ℕ) where
  row : ℕ → ℕ → Prop
  col : ℕ → ℕ → Prop
  row_ok : ∀ {i w}, row i w → w ∈ s ∧ w.testBit i = true
  col_ok : ∀ {j w}, col j w → w ∈ s ∧ w.testBit j = false
  cell : ∀ {i j}, z.testBit i = true → z.testBit j = false → ∃! w, row i w ∧ col j w

def Tiles.leaf (w : ℕ) : Tiles {w} w where
  row i v := v = w ∧ w.testBit i = true
  col j v := v = w ∧ w.testBit j = false
  row_ok := by rintro i v ⟨rfl, hi⟩; exact ⟨by simp, hi⟩
  col_ok := by rintro j v ⟨rfl, hj⟩; exact ⟨by simp, hj⟩
  cell := by intro i j hi hj; exact ⟨w, ⟨⟨rfl, hi⟩, ⟨rfl, hj⟩⟩, fun v hv => hv.1.1⟩

theorem unique_left {l r : Finset ℕ} (hd : Disjoint l r)
    {x y : ℕ} (a : Tiles l x) (b : Tiles r y) (i j : ℕ)
    (h : ∃! w, a.row i w ∧ a.col j w) :
    ∃! w, (a.row i w ∨ b.row i w) ∧ a.col j w := by
  rw [Finset.disjoint_left] at hd
  obtain ⟨w, ⟨hp, hn⟩, hu⟩ := h
  refine ⟨w, ⟨Or.inl hp, hn⟩, ?_⟩
  rintro v ⟨ha | hb, hc⟩
  · exact hu v ⟨ha, hc⟩
  · exact False.elim (hd (a.col_ok hc).1 (b.row_ok hb).1)

theorem unique_col_left {l r : Finset ℕ} (hd : Disjoint l r)
    {x y : ℕ} (a : Tiles l x) (b : Tiles r y) (i j : ℕ)
    (h : ∃! w, a.row i w ∧ a.col j w) :
    ∃! w, a.row i w ∧ (a.col j w ∨ b.col j w) := by
  rw [Finset.disjoint_left] at hd
  obtain ⟨w, ⟨hp, hn⟩, hu⟩ := h
  refine ⟨w, ⟨hp, Or.inl hn⟩, ?_⟩
  rintro v ⟨hr, ha | hb⟩
  · exact hu v ⟨hr, ha⟩
  · exact False.elim (hd (a.row_ok hr).1 (b.col_ok hb).1)

def Tiles.meet {l r : Finset ℕ} {x y : ℕ} (hd : Disjoint l r) (a : Tiles l x) (b : Tiles r y) :
    Tiles (l ∪ r) (x &&& y) where
  row i w := a.row i w ∨ b.row i w
  col j w := if x.testBit j then b.col j w else a.col j w
  row_ok := by
    rintro i w (hw | hw)
    · exact ⟨Finset.mem_union_left _ (a.row_ok hw).1, (a.row_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.row_ok hw).1, (b.row_ok hw).2⟩
  col_ok := by
    intro j w hw
    split at hw
    · exact ⟨Finset.mem_union_right _ (b.col_ok hw).1, (b.col_ok hw).2⟩
    · exact ⟨Finset.mem_union_left _ (a.col_ok hw).1, (a.col_ok hw).2⟩
  cell := by
    intro i j hi hj
    simp only [Nat.testBit_land, Bool.and_eq_true] at hi
    cases hx : x.testBit j with
    | false => simpa only [hx, Bool.false_eq_true, if_false] using unique_left hd a b i j (a.cell hi.1 hx)
    | true =>
      have hy : y.testBit j = false := by simpa [Nat.testBit_land, hx] using hj
      simpa only [hx, if_true, or_comm (a := b.row i _)] using unique_left hd.symm b a i j (b.cell hi.2 hy)

def Tiles.join {l r : Finset ℕ} {x y : ℕ} (hd : Disjoint l r) (a : Tiles l x) (b : Tiles r y) :
    Tiles (l ∪ r) (x ||| y) where
  row i w := if x.testBit i then a.row i w else b.row i w
  col j w := a.col j w ∨ b.col j w
  row_ok := by
    intro i w hw
    split at hw
    · exact ⟨Finset.mem_union_left _ (a.row_ok hw).1, (a.row_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.row_ok hw).1, (b.row_ok hw).2⟩
  col_ok := by
    rintro j w (hw | hw)
    · exact ⟨Finset.mem_union_left _ (a.col_ok hw).1, (a.col_ok hw).2⟩
    · exact ⟨Finset.mem_union_right _ (b.col_ok hw).1, (b.col_ok hw).2⟩
  cell := by
    intro i j hi hj
    simp only [Nat.testBit_lor, Bool.or_eq_false_iff] at hj
    cases hx : x.testBit i with
    | true => simpa only [hx, if_true] using unique_col_left hd a b i j (a.cell hx hj.1)
    | false =>
      have hy : y.testBit i = true := by simpa [Nat.testBit_lor, hx] using hi
      simpa only [hx, Bool.false_eq_true, if_false, or_comm (a := b.col j _)] using
        unique_col_left hd.symm b a i j (b.cell hy hj.2)

theorem tiles_exist {M : ℕ} {s : Finset ℕ} {w : ℕ} (t : Tree (bopM M) s w) : Nonempty (Tiles s w) := by
  induction t with
  | leaf w => exact ⟨Tiles.leaf w⟩
  | node tl tr hd hop ihl ihr =>
    obtain ⟨a⟩ := ihl
    obtain ⟨b⟩ := ihr
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hop
    rcases hop.1 with rfl | rfl
    · exact ⟨Tiles.meet hd a b⟩
    · exact ⟨Tiles.join hd a b⟩


lemma of_trace {m t n : ℕ} {zs : List ℕ} {S : Finset ℕ}
    (run : liveTrace (bopM m) (uopM m) t n zs S) :
    live (bopM m) (uopM m) t zs.length S := by
  induction zs generalizing S n with
  | nil => exact run
  | cons z zs ih =>
    rcases run with ⟨_, op, ⟨A, rest, step, fresh, hs, rfl⟩, tail⟩
    cases op
    · obtain ⟨a, b, ab, rfl, hz⟩ := step
      have he : S = insert a (insert b rest) := by simpa using hs
      exact Or.inr (Or.inl ⟨a, he ▸ Finset.mem_insert_self _ _, b,
        he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ab, z, hz, fresh,
        rest, he, ih tail⟩)
    · obtain ⟨a, rfl, hz⟩ := step
      have he : S = insert a rest := by simpa using hs
      obtain ⟨_, _, tail'⟩ := tail
      exact Or.inr (Or.inr ⟨a, he ▸ Finset.mem_insert_self _ _, z, hz, fresh,
        rest, he, ih tail'⟩)

lemma tight_tiles {m t nu k : ℕ} {zs : List ℕ} {S : Finset ℕ}
    (run : liveTrace (bopM m) (uopM m) t nu zs S) (length : zs.length ≤ k)
    (tight : S.card = k + 1) : Nonempty (Tiles S t) := by
  have l := of_trace run
  have h := live_card l
  have eq : S.card = zs.length + 1 := by omega
  exact tiles_exist (tree_of_live l eq)

end PEqualNP.Outside.V_meta_124687__k15.Tight
