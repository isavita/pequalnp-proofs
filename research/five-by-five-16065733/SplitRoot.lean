import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux

theorem splitPositiveRoot (m value opposite comparisons guard depth n : Nat) (s : St)
    (notGoal : !isGoalW value s.ws = true)
    (binary : (kidsLB m comparisons guard (depth+2) s).all (fun q =>
      !noptF m value opposite comparisons guard (depth+2) (n+1) q.ls q.pz q.ws) = true)
    (unary : (kidsLU m comparisons guard (depth+2) s).all (fun q =>
      !noptF m value opposite comparisons guard (depth+2) n q.ls q.pz q.ws) = true) :
    !noptF m value opposite comparisons guard (depth+3) (n+1) s.ls s.pz s.ws = true := by
  have h := expand_refute m value opposite comparisons guard depth (n+1) [s]
    (by simpa using notGoal)
    (by simpa [Nat.beq] using binary)
    (by simpa [Nat.beq] using unary)
  simpa using h

end PEqualNP.Outside.V_meta_123881_aux
