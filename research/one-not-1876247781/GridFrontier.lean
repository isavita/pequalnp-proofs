import GridChildPrices

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

abbrev Move := ℕ × St

/-- Binary gates retain the available NOT. A first NOT spends it. -/
def moves (mask : ℕ) : List Move :=
  ((kidsLB CELL_FULL compareBits 0 13 (initialWireSet mask)).map (fun s => (1, s))) ++
  ((kidsLU CELL_FULL compareBits 0 13 (initialWireSet mask)).map (fun s => (0, s)))

def continues (move : Move) : Prop :=
  feasibleBranch INP_ALL CELL_FULL TARGET_FULL [] 1 13 move.1 move.2

private def openMove (bank : List Voucher) (move : Move) : Bool :=
  !(bank.any (fun v => v.covers CELL_FULL TARGET_FULL 13 move.1 move.2))

def indices (bank : List Voucher) (mask : ℕ) : List ℕ :=
  (((moves mask).zipIdx.filter (fun p => openMove bank p.1)).map Prod.snd)

def Necessary (mask count : ℕ) (pending : List ℕ) : Prop :=
  (moves mask).length = count ∧
  ∀ p ∈ (moves mask).zipIdx, continues p.1 → p.2 ∈ pending

theorem necessary_of_prices {mask count : ℕ} {pending : List ℕ}
    (bank : List Voucher) (valid : ∀ v ∈ bank, v.correct)
    (size : (moves mask).length = count) (checked : indices bank mask = pending) :
    Necessary mask count pending := by
  refine ⟨size, ?_⟩
  intro p hm hc
  rw [← checked]
  apply List.mem_map.mpr
  refine ⟨p, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
  unfold openMove
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro h
  obtain ⟨v, hv, hit⟩ := List.any_eq_true.mp h
  simp only [Voucher.covers, Bool.and_eq_true, decide_eq_true_eq] at hit
  apply dismissRestriction hit.2 _ hc
  intro possible
  exact valid _ hv (build_mono_u possible hit.1)

/-- A surviving 14-gate run must continue at an index on the published list. -/
theorem continuation_index {mask count : ℕ} {pending : List ℕ}
    (frontier : Necessary mask count pending)
    (unfinished : (initialWireSet mask).ws.map W.tt ≠ [TARGET_FULL])
    (start : feasibleBranch INP_ALL CELL_FULL TARGET_FULL [] 1 14 1 (initialWireSet mask)) :
    ∃ q ∈ (moves mask).zipIdx, q.2 ∈ pending ∧ continues q.1 := by
  obtain ⟨prices,zs,length,unique,words,holds,trace⟩ := start
  obtain ⟨isU,remaining,child,mem,budget,rest,short,unique',words',holds',trace'⟩ :=
    step_kidsL (k := 11) (valid_mkPairs CELL_FULL TARGET_FULL (List.range NM))
      prices unique words holds trace length unfinished
  have emit (q : Move) (member : q ∈ moves mask) (possible : continues q) :
      ∃ p ∈ (moves mask).zipIdx, p.2 ∈ pending ∧ continues p.1 := by
    rw [← List.zipIdx_map_fst 0 (moves mask)] at member
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp member
    exact ⟨p,hp,frontier.2 p hp (eq ▸ possible), eq ▸ possible⟩
  cases isU with
  | false =>
    simp only [Nat.beq, Bool.false_eq_true, ite_false] at mem budget
    subst remaining
    have hm : child ∈ kidsLB CELL_FULL fullComparisons 0 13 (initialWireSet mask) := mem
    rw [compareBits_correct] at hm
    exact emit (1,child) (List.mem_append_left _ (List.mem_map.mpr ⟨child,hm,rfl⟩))
      ⟨prices,rest,short,unique',words',holds',trace'⟩
  | true =>
    simp only [Nat.beq, Bool.false_eq_true, ite_false, ite_true] at mem budget
    have zero : remaining = 0 := by omega
    subst remaining
    have hm : child ∈ kidsLU CELL_FULL fullComparisons 0 13 (initialWireSet mask) := mem
    rw [compareBits_correct] at hm
    exact emit (0,child) (List.mem_append_right _ (List.mem_map.mpr ⟨child,hm,rfl⟩))
      ⟨prices,rest,short,unique',words',holds',trace'⟩

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.continuation_index
