import CoreMinor991
import SplitRoot
import CoreChildren991B
import CoreChildren991U

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block991_known (s : St) (bs us : List St) (pb pu : St → Bool)
    (ng : !isGoalW 337093 s.ws = true) (hb : bs.all pb = true) (hu : us.all pu = true)
    (eb : bs = kidsLB 507375 0xffffffffffffffff 0x820820820820820820820820820 9 s) (eu : us = kidsLU 507375 0xffffffffffffffff 0x820820820820820820820820820 9 s)
    (fb : pb = fun q => !noptF 507375 337093 170282 0xffffffffffffffff 0x820820820820820820820820820 9 10 q.ls q.pz q.ws)
    (fu : pu = fun q => !noptF 507375 337093 170282 0xffffffffffffffff 0x820820820820820820820820820 9 9 q.ls q.pz q.ws) :
    ¬ feasibleBranch coreBasis991 507375 337093 coreCuts991 10 10 10 s := by
  subst bs us pb pu
  apply dismissSearch (by decide +kernel) (by decide +kernel) (pairsMask := 0xffffffffffffffff) (guard := 0x820820820820820820820820820) (by decide +kernel) (by decide +kernel)
  exact splitPositiveRoot 507375 337093 170282 0xffffffffffffffff 0x820820820820820820820820820 7 9 s ng hb hu

private theorem block991x4 : ¬ feasibleBranch coreBasis991 507375 337093 coreCuts991 10 10 10 k991s4 := block991_known k991s4 k991groupB k991groupU k991testB k991testU (by decide +kernel) k991allB k991allU rfl rfl rfl rfl
theorem coreLower991 : localRefute coreBasis991 507375 10 10 := by
  have rejected : ∀ s ∈ coreRoots991, ¬ feasibleBranch coreBasis991 507375 337093 coreCuts991 10 10 10 s := by
    rw [k991starts]
    exact ball_cons (block991x0) (ball_cons (block991x1) (ball_cons (block991x2) (ball_cons (block991x3) (ball_cons (block991x4) (ball_nil)))))
  apply checkPreparedRoots coreCfg991 corePrices991
  intro l hl
  exact rejected _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
end PEqualNP.Outside.V_meta_123881_aux
