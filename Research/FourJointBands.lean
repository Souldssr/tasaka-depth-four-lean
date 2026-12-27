import FourJointPack

/-! Certificates can be checked in row intervals to limit peak memory. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Joint

def passed (p s : ℕ) (r : ℕ → Mode) (z : ℕ → Point) (w : ℕ → ℕ) (i : ℕ) :=
  Packed.checkProduct 24 65535 p s i
    (Packed.sumUp (fun j => digit p (entry 0 (r j) (z i)) * row s w j) s)

def band (f : ℕ → Bool) (i n : ℕ) := Packed.test (fun j => f (i+j)) n

theorem join {f : ℕ → Bool} {i n : ℕ}
    (h : Packed.test f i = true) (l : band f i n = true) :
    Packed.test f (i+n) = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [band,Packed.test,Bool.and_eq_true] at l
    rw [Nat.add_succ,Packed.test,Bool.and_eq_true]
    exact ⟨l.1,ih l.2⟩

theorem bands {p s : ℕ} {r : ℕ → Mode} {z : ℕ → Point} {w : ℕ → ℕ}
    (h : Packed.test (passed p s r z w) s = true)
    (a : 1 < p ∧ 1 + p*65535 < 2^24 ∧ s*(p*127) < 2^24) :
    verify p s r z w = true := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨a,h⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Joint.join
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Joint.bands
end Joint
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
