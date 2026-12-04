import SharedHierarchy

namespace PEqualNP.Outside.V_meta_125004_aux.SharedSignal

/-- Each input has one role among the ordered shared groups and the two
possible signs of the remaining inputs. -/
structure RepresentsLayers (m t : Nat) (s : Finset Nat) (known : List Nat) (n : Nat)
    (role signal : Nat → Nat) : Prop where
  increasing : ∀ j < n, ∀ p q, m.testBit p = true → m.testBit q = true →
    (∀ u ∈ known, rises u p q) → (∀ h < j, rises (signal h) p q) →
    (∀ w ∈ s, role w = j → rises w p q) → rises (signal j) p q
  result : ∀ p q, m.testBit p = true → m.testBit q = true →
    (∀ u ∈ known, u.testBit p = u.testBit q) → (∀ h < n, (signal h).testBit p = (signal h).testBit q) →
    (∀ w ∈ s, role w = n → rises w p q) → (∀ w ∈ s, role w = n+1 → rises w q p) → rises t p q

private theorem representation {m t s known n} (h : hierarchy n m t s known) :
    ∃ role signal, RepresentsLayers m t s known n role signal := by
  induction n generalizing s known with
  | zero =>
    obtain ⟨d,use⟩ := h
    refine ⟨fun w => if d w then 0 else 1,fun _ => 0,⟨by simp,?_⟩⟩
    intro p q hp hq fixed _ pos neg
    apply use p q hp hq fixed
    intro w hw
    cases sign : d w
    · exact neg w hw (by simp [sign])
    · exact pos w hw (by simp [sign])
  | succ n ih =>
    obtain ⟨g,u,mono,next⟩ := h
    obtain ⟨r,v,model⟩ := ih next
    let role w := if g w then 0 else r w + 1
    let signal : Nat → Nat | 0 => u | k+1 => v k
    refine ⟨role,signal,⟨?_,?_⟩⟩
    · intro j limit p q hp hq earlier prior wires
      cases j with
      | zero =>
        exact mono p q hp hq earlier (fun w hw gr => wires w hw (by simp [role,gr]))
      | succ j =>
        apply model.increasing j (by omega) p q hp hq
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | old
          · exact prior 0 (by omega)
          · exact earlier _ old
        · intro k hk
          exact prior (k+1) (by omega)
        · intro w hw eq
          obtain ⟨inSet,gr⟩ := Finset.mem_filter.mp hw
          exact wires w inSet (by simp [role,gr,eq])
    · intro p q hp hq earlier prior pos neg
      apply model.result p q hp hq
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | old
        · exact prior 0 (by omega)
        · exact earlier _ old
      · intro k hk
        exact prior (k+1) (by omega)
      · intro w hw eq
        obtain ⟨old,gr⟩ := Finset.mem_filter.mp hw
        exact pos w old (by simp [role,gr,eq])
      · intro w hw eq
        obtain ⟨old,gr⟩ := Finset.mem_filter.mp hw
        exact neg w old (by simp [role,gr,eq])

theorem traceLayers {m t s zs nb} (d : Nat) (trace : e1 (a9 m) (d1 m) t nb zs s)
    (len : zs.length ≤ s.card+d) : ∃ role signal, RepresentsLayers m t s [] d role signal :=
  representation (traceHierarchy d trace len)

#print axioms traceLayers
end PEqualNP.Outside.V_meta_125004_aux.SharedSignal
