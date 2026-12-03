import CircuitSupportLedger
import RootBridge
import Frontier2015
import Frontier2047
import Frontier3551
import Frontier3575
import Frontier3583
import Frontier3839
import Frontier3959
import Frontier3967
import Frontier4063
import Frontier4079
import Frontier4087
import Frontier4091
import Frontier4093
import Frontier4094
import Frontier4095

namespace PEqualNP.Outside.V_meta_124687__k15.Frontier

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Starting mask, number of normalized first moves, and indices still requiring proof. -/
def remainingMoves : List (ℕ × ℕ × List ℕ) := [
    (2015, 166, pending2015),
    (2047, 255, pending2047),
    (3551, 163, pending3551),
    (3575, 167, pending3575),
    (3583, 251, pending3583),
    (3839, 251, pending3839),
    (3959, 170, pending3959),
    (3967, 251, pending3967),
    (4063, 249, pending4063),
    (4079, 241, pending4079),
    (4087, 255, pending4087),
    (4091, 245, pending4091),
    (4093, 245, pending4093),
    (4094, 255, pending4094),
    (4095, 402, pending4095)]

theorem remaining_statistics :
    remainingMoves.map Prod.fst = supportIDs.filter (fun m => !(excludedSupports.contains m)) ∧
    (remainingMoves.map (fun r => r.2.1)).sum = 3566 ∧
    (remainingMoves.map (fun r => r.2.2.length)).sum = 1623 ∧
    ∀ r ∈ remainingMoves, Necessary r.1 r.2.1 r.2.2 := by
  refine ⟨by decide +kernel, by decide, by decide, ?_⟩
  exact ball_cons frontier2015 (ball_cons frontier2047 (ball_cons frontier3551 (ball_cons frontier3575 (ball_cons frontier3583 (ball_cons frontier3839 (ball_cons frontier3959 (ball_cons frontier3967 (ball_cons frontier4063 (ball_cons frontier4079 (ball_cons frontier4087 (ball_cons frontier4091 (ball_cons frontier4093 (ball_cons frontier4094 (ball_cons frontier4095 (ball_nil)))))))))))))))

private theorem unfinished (mask : ℕ) (hm : mask ∈ supportIDs) :
    (initialWireSet mask).ws.map W.tt ≠ [TARGET_FULL] := by
  have allInputs : supportIDs.all (fun m => decide ((initialWireSet m).ws.map W.tt ≠ [TARGET_FULL])) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allInputs mask hm)

/-- Excluding the listed residual continuations implies the desk statement verbatim. -/
theorem exact_of_remaining_moves
    (exclude : ∀ r ∈ remainingMoves, ∀ q ∈ (moves r.1).zipIdx, q.2 ∈ r.2.2 → ¬ continues q.1) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val)) C →
      15 ≤ C.size) := by
  apply exact_of_supports
  intro mask hm
  by_cases done : mask ∈ excludedSupports
  · exact verified_supports.2.2.2 mask done
  · have mem : mask ∈ supportIDs.filter (fun i => !(excludedSupports.contains i)) :=
      List.mem_filter.mpr ⟨hm, by simpa using done⟩
    rw [← remaining_statistics.1] at mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    intro start
    obtain ⟨q,hq,openIndex,possible⟩ := continuation_index (remaining_statistics.2.2.2 r hr) (unfinished r.1 hm) start
    exact exclude r hr q hq openIndex possible

end PEqualNP.Outside.V_meta_124687__k15.Frontier

#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.remaining_statistics
#print axioms PEqualNP.Outside.V_meta_124687__k15.Frontier.exact_of_remaining_moves
