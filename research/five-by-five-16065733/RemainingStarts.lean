import PricedRoot759
import PricedRoot763
import PricedRoot765
import PricedRoot766
import PricedRoot767
import PricedRoot887
import PricedRoot891
import PricedRoot893
import PricedRoot894
import PricedRoot895
import PricedRoot951
import PricedRoot955
import PricedRoot957
import PricedRoot958
import PricedRoot959
import PricedRoot983
import PricedRoot987
import PricedRoot989
import PricedRoot990
import PricedRoot991
import Construction

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def remainingMasks : List Nat := [495, 503, 507, 509, 510, 511, 751, 879, 943, 975, 1007, 1015, 1019, 1021, 1022, 1023]
def remainingStarts : List St := [root12x495, root12x503, root12x507, root12x509, root12x510, root12x511, root12x751, root12x879, root12x943, root12x975, root12x1007, root12x1015, root12x1019, root12x1021, root12x1022, root12x1023]
theorem remaining_count : remainingStarts.length = 16 ∧ (remainingMasks.length = 16) := by decide +kernel
theorem starting_counts : roots12.length = 36 ∧ remainingStarts.length = 16 ∧ roots12.length - remainingStarts.length = 20 := by
  rw [rootsEq12]
  decide +kernel
theorem remaining_masks_decode : rootsFromMasks rootWords allowance12 remainingMasks = remainingStarts := by decide +kernel
theorem enough_to_close (openCases : ∀ s ∈ remainingStarts, ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 s) : localRefute INP_ALL 33554431 12 12 := by
  have allRoots : ∀ s ∈ roots12, ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 s := by
    rw [rootsEq12]
    exact ball_cons (openCases root12x495 (by decide +kernel)) (ball_cons (openCases root12x503 (by decide +kernel)) (ball_cons (openCases root12x507 (by decide +kernel)) (ball_cons (openCases root12x509 (by decide +kernel)) (ball_cons (openCases root12x510 (by decide +kernel)) (ball_cons (openCases root12x511 (by decide +kernel)) (ball_cons (openCases root12x751 (by decide +kernel)) (ball_cons (excludedRoot759) (ball_cons (excludedRoot763) (ball_cons (excludedRoot765) (ball_cons (excludedRoot766) (ball_cons (excludedRoot767) (ball_cons (openCases root12x879 (by decide +kernel)) (ball_cons (excludedRoot887) (ball_cons (excludedRoot891) (ball_cons (excludedRoot893) (ball_cons (excludedRoot894) (ball_cons (excludedRoot895) (ball_cons (openCases root12x943 (by decide +kernel)) (ball_cons (excludedRoot951) (ball_cons (excludedRoot955) (ball_cons (excludedRoot957) (ball_cons (excludedRoot958) (ball_cons (excludedRoot959) (ball_cons (openCases root12x975 (by decide +kernel)) (ball_cons (excludedRoot983) (ball_cons (excludedRoot987) (ball_cons (excludedRoot989) (ball_cons (excludedRoot990) (ball_cons (excludedRoot991) (ball_cons (openCases root12x1007 (by decide +kernel)) (ball_cons (openCases root12x1015 (by decide +kernel)) (ball_cons (openCases root12x1019 (by decide +kernel)) (ball_cons (openCases root12x1021 (by decide +kernel)) (ball_cons (openCases root12x1022 (by decide +kernel)) (ball_cons (openCases root12x1023 (by decide +kernel)) (ball_nil))))))))))))))))))))))))))))))))))))
  apply checkPreparedRoots cfg12 (rootPrices 12)
  intro l hl
  exact allRoots _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem exact_of_remaining_starts
    (openCases : ∀ s ∈ remainingStarts, ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 s) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧
      Represents (fun i j : Fin 5 => Nat.testBit 16065733 (5 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 10 C →
      Represents (fun i j : Fin 5 => Nat.testBit 16065733 (5 * i.val + j.val)) C → 13 ≤ C.size) :=
  ⟨upper13, fun C fan _ correct => full_lower (enough_to_close openCases) C fan correct⟩

/-- The remaining obligations are indexed by the ten-bit set of live inputs.
Bits zero through four are row wires. Bits five through nine are column wires. -/
def excludesMask (bits : Nat) : Prop :=
  let ws := selectWires rootWords bits
  ¬ feasibleBranch INP_ALL 33554431 16065733 rootCuts 12 12 12 ⟨0, allowance12 - sumC ws, ws⟩

theorem exact_of_remaining_masks
    (each : ∀ bits ∈ remainingMasks, excludesMask bits) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧
      Represents (fun i j : Fin 5 => Nat.testBit 16065733 (5 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 10 C →
      Represents (fun i j : Fin 5 => Nat.testBit 16065733 (5 * i.val + j.val)) C → 13 ≤ C.size) := by
  apply exact_of_remaining_starts
  intro s hs
  rw [← remaining_masks_decode] at hs
  obtain ⟨bits, hbits, rfl⟩ := List.mem_map.mp hs
  exact each bits hbits

end PEqualNP.Outside.V_meta_123881_aux

#print axioms PEqualNP.Outside.V_meta_123881_aux.exact_of_remaining_starts
#print axioms PEqualNP.Outside.V_meta_123881_aux.exact_of_remaining_masks
