import IntegerMatrixPrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
namespace SixTable

def signedMatrix (bits : Nat) (negative : Bool) : Matrix (Fin 6) (Fin 6) Int := fun i j =>
  if bits.testBit (6 * i.val + j.val) != negative then 1 else 0

structure Encoded where
  diagonal : Nat
  left : Nat
  right : Nat
  undoLeft : Nat
  undoRight : Nat
  deriving Inhabited

def coefficient (word index : Nat) : Int :=
  let byte := (word >>> (8 * index)) % 256
  if byte % 2 = 0 then Int.ofNat (byte / 2) else Int.negSucc (byte / 2)

def square (word : Nat) : Matrix (Fin 6) (Fin 6) Int := fun i j => coefficient word (6 * i.val + j.val)

def Encoded.decode (e : Encoded) : IntegralReduction (Fin 6) :=
  ⟨fun i => coefficient e.diagonal i.val, square e.left, square e.right, square e.undoLeft, square e.undoRight⟩

def agrees (M N : Matrix (Fin 6) (Fin 6) Int) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j => M i j == N i j

theorem agrees_sound {M N : Matrix (Fin 6) (Fin 6) Int} (ok : agrees M N = true) : M = N := by
  apply Matrix.ext
  intro i j
  have row := List.all_eq_true.mp ok i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp row j (List.mem_finRange j))

def check (bits : Nat) (negative : Bool) (e : Encoded) : Bool :=
  let w := e.decode
  let M := signedMatrix bits negative
  let D := Matrix.diagonal w.diagonal
  agrees (w.left * M * w.right) D && agrees (w.undoLeft * D * w.undoRight) M

theorem check_sound {bits : Nat} {negative : Bool} {e : Encoded} (h : check bits negative e = true) :
    e.decode.Valid (signedMatrix bits negative) := by
  obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨agrees_sound first, agrees_sound second⟩

structure Entry where
  bits : Nat
  positive : Encoded
  negative : Encoded

def Entry.result (e : Entry) (negative : Bool) : Encoded := if negative then e.negative else e.positive

def Entry.checked (e : Entry) : Bool := check e.bits false e.positive && check e.bits true e.negative

theorem Entry.valid {e : Entry} (ok : e.checked = true) (negative : Bool) :
    (e.result negative).decode.Valid (signedMatrix e.bits negative) := by
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp ok
  cases negative
  · exact check_sound pos
  · exact check_sound neg

theorem Entry.price {e : Entry} (ok : e.checked = true) (negative : Bool) {K X : Type*}
    [Field K] [DecidableEq K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X)
    {r : Nat} (hr : 0 < r)
    (count : (∑ i : Fin 6, if ((e.result negative).decode.diagonal i : K) = 0 then 0 else 1) = r) :
    P.price (tableTensor (castTable K (signedMatrix e.bits negative))) p =
      dist (p 0) (p 1) * Real.logb 2 r := IntegralReduction.price (Entry.valid ok negative) P p hr count

#print axioms check_sound
#print axioms Entry.price
end SixTable
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
