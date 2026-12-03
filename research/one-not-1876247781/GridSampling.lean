import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15

/-- At destination position j read the truth value at source position cells[j].
The mask may discard positions. Different positions may read the same cell. -/
def sampleCells (cells : List ℕ) (mask w : ℕ) : ℕ :=
  enc (cells.map (fun i => w.testBit i)) &&& mask

private lemma sample_bit (cells : List ℕ) (m w j : ℕ) :
    (sampleCells cells m w).testBit j =
      ((if h : j < cells.length then w.testBit cells[j] else false) && m.testBit j) := by
  rw [sampleCells, Nat.testBit_land, testBit_enc, getD_map_bool]

private lemma sampled_and (cells : List ℕ) (m x y : ℕ) :
    sampleCells cells m (x &&& y) = sampleCells cells m x &&& sampleCells cells m y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < cells.length <;> cases b : m.testBit i <;> simp [sample_bit,h,b]

private lemma sampled_or (cells : List ℕ) (m x y : ℕ) :
    sampleCells cells m (x ||| y) = sampleCells cells m x ||| sampleCells cells m y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < cells.length <;> cases b : m.testBit i <;> simp [sample_bit,h,b]

private lemma sampled_xor (cells : List ℕ) (m x y : ℕ) :
    sampleCells cells m (x ^^^ y) = sampleCells cells m x ^^^ sampleCells cells m y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < cells.length <;> cases b : m.testBit i <;> simp [sample_bit,Nat.testBit_xor,h,b]

private lemma clipped (cells : List ℕ) (m w : ℕ) :
    sampleCells cells m w &&& m = sampleCells cells m w := by
  simp [sampleCells]

private def mapsInto (p : ℕ → ℕ) (m : ℕ) (S V : Finset ℕ) : Prop :=
  ∀ w ∈ S, inAvailM m V (p w)

private lemma already_known {p m S V z} (h : mapsInto p m S V) (hz : inAvailM m V (p z)) :
    mapsInto p m (insert z S) V := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hz
  · exact h _ hw

private lemma newly_added {p m S V z} (h : mapsInto p m S V) :
    mapsInto p m (insert z S) (insert (p z) V) := by
  apply already_known _ (Or.inr (Or.inr (Finset.mem_insert_self _ _)))
  intro w hw
  rcases h _ hw with h0 | h1 | member
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Finset.mem_insert_of_mem member))

private lemma sampled_binary {p : ℕ → ℕ} {A B a b z : ℕ} {V : Finset ℕ}
    (closed : ∀ x, p x &&& B = p x)
    (lands : ∀ x y, p (x &&& y) = p x &&& p y) (lors : ∀ x y, p (x ||| y) = p x ||| p y)
    (op : z ∈ bopM A a b) (ha : inAvailM B V (p a)) (hb : inAvailM B V (p b)) :
    inAvailM B V (p z) ∨ (∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ p z ∈ bopM B u v) := by
  by_cases zero : p z = 0
  · exact Or.inl (Or.inl zero)
  by_cases full : p z = B
  · exact Or.inl (Or.inr (Or.inl full))
  have ops := (Finset.mem_filter.mp op).1
  have op' : p z ∈ bopM B (p a) (p b) := by
    refine Finset.mem_filter.mpr ⟨?_, zero, full⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ops ⊢
    exact ops.elim (fun e => Or.inl (e ▸ lands _ _)) (fun e => Or.inr (e ▸ lors _ _))
  simpa only [closed] using restrict_step_bop (M' := B) V
    (by simpa only [closed] using ha) (by simpa only [closed] using hb) op'

private lemma sampled_unary {p : ℕ → ℕ} {A B a z : ℕ} {V : Finset ℕ}
    (closed : ∀ x, p x &&& B = p x) (complement : ∀ x, p (A ^^^ x) = B ^^^ p x)
    (op : z ∈ uopM A a) (ha : inAvailM B V (p a)) :
    inAvailM B V (p z) ∨ (∃ u ∈ V, p z ∈ uopM B u) := by
  by_cases zero : p z = 0
  · exact Or.inl (Or.inl zero)
  by_cases full : p z = B
  · exact Or.inl (Or.inr (Or.inl full))
  have eq := Finset.mem_singleton.mp (Finset.mem_filter.mp op).1
  have op' : p z ∈ uopM B (p a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (eq ▸ complement _), zero, full⟩
  simpa only [closed] using restrict_step_uop (M := B) (M' := B) (by simp) V
    (by simpa only [closed] using ha) op'

private theorem build_sampled {p : ℕ → ℕ} {A B goal k nu : ℕ} {S V : Finset ℕ}
    (clip : ∀ x, p x &&& B = p x)
    (land : ∀ x y, p (x &&& y) = p x &&& p y) (lor : ∀ x y, p (x ||| y) = p x ||| p y)
    (neg : ∀ x, p (A ^^^ x) = B ^^^ p x)
    (proper : p goal ≠ 0 ∧ p goal ≠ B)
    (mapped : mapsInto p B S V) (run : build (bopM A) (uopM A) goal k nu S) :
    build (bopM B) (uopM B) (p goal) k nu V := by
  induction k generalizing nu S V with
  | zero =>
    rcases mapped goal run with h0 | h1 | hm
    · exact (proper.1 h0).elim
    · exact (proper.2 h1).elim
    · exact hm
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,_,z,op,tail⟩ | ⟨u,rfl,a,ha,z,op,tail⟩
    · exact Or.inl (ih mapped skip)
    · rcases sampled_binary clip land lor op (mapped a ha) (mapped b hb) with known | ⟨x,hx,y,hy,ne,hz⟩
      · exact Or.inl (ih (already_known mapped known) tail)
      · exact Or.inr (Or.inl ⟨x,hx,y,hy,ne,p z,hz,ih (newly_added mapped) tail⟩)
    · rcases sampled_unary clip neg op (mapped a ha) with known | ⟨x,hx,hz⟩
      · exact Or.inl (build_mono_u (ih (already_known mapped known) tail) (Nat.le_succ _))
      · exact Or.inr (Or.inr ⟨u,rfl,x,hx,p z,hz,ih (newly_added mapped) tail⟩)

/-- A projection between two truth tables may repeat observations or identify
input signals. Any lower bound for the destination transfers to the source,
with the same bounds on total gates and NOT gates. -/
theorem sampled_gate_lower_transport {A B sourceTarget destTarget k nu : ℕ}
    {source destination : Finset ℕ} (cells : List ℕ)
    (area : sampleCells cells B A = B)
    (target : sampleCells cells B sourceTarget = destTarget)
    (proper : destTarget ≠ 0 ∧ destTarget ≠ B)
    (inputs : ∀ w ∈ source, inAvailM B destination (sampleCells cells B w))
    (lower : ¬ build (bopM B) (uopM B) destTarget k nu destination) :
    ¬ build (bopM A) (uopM A) sourceTarget k nu source := by
  intro run
  have h := build_sampled (clipped cells B) (sampled_and cells B) (sampled_or cells B)
    (fun x => by rw [sampled_xor,area]) (target ▸ proper) inputs run
  rw [target] at h
  exact lower h

/-- A non-injective selection of observations and an identification of input
signals with known signals or constants preserve both gate budgets.
A lower bound for the sampled observations therefore transfers to the source. -/
theorem transfer_sampled_floor {A B k nu : ℕ} {raw known : List ℕ} (cells : List ℕ)
    (area : sampleCells cells B A = B)
    (target : sampleCells cells B (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (proper : TARGET_FULL &&& B ≠ 0 ∧ TARGET_FULL &&& B ≠ B)
    (inputs : ∀ w ∈ localInputs raw A, inAvailM B (localInputs known B) (sampleCells cells B w))
    (verified : localRefute known B k nu) : localRefute raw A k nu :=
  sampled_gate_lower_transport cells area target proper inputs verified

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.sampled_gate_lower_transport
#print axioms PEqualNP.Outside.V_meta_124687__k15.transfer_sampled_floor
