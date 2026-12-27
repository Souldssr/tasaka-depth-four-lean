import FourCrownMod
import FourCertificate

/-! Integer certificates for the probe matrices. A witness contains the
right inverse in each exponent class, with one row-major base-32 integer
per matrix. Every matrix on the left is evaluated from the equation. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumZ f n + f n

theorem sumZ_eq (f : ℕ → ℤ) (s : ℕ) : sumZ f s = ∑ i : Fin s, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction s with
  | zero => simp [sumZ]
  | succ s ih => rw [sumZ,ih,sum_range_succ]

def wit (s : ℕ) (w : ℕ → ℕ) (l i j : ℕ) : ℤ := (w l / 32^(i*s+j)) % 32

def check (p s : ℕ) (r : ℕ → Mode) (z : ℕ → Point) (w : ℕ → ℕ) : Bool :=
  Packed.test (fun l => Packed.test (fun i => Packed.test (fun j =>
    (sumZ (fun k => entry l (r k) (z i) * wit s w l k j) s % (p : ℤ) ==
      if i = j then (1 : ℤ) else 0)) s) s) p

theorem check_sound {p s : ℕ} {r : ℕ → Mode} {z : ℕ → Point} {w : ℕ → ℕ}
    (c : check p s r z w = true) (l : ℕ) (hl : l < p) :
    ∃ W : Matrix (Fin s) (Fin s) ℤ,
      (block l (fun j => r j.val) (fun i => z i.val) * W).map (Int.castRingHom (ZMod p)) = 1 := by
  refine ⟨Matrix.of (fun i j => wit s w l i.val j.val), ?_⟩
  ext i j
  have a := Packed.test_ok (Packed.test_ok (Packed.test_ok c l hl) i.val i.isLt) j.val j.isLt
  rw [beq_iff_eq,sumZ_eq] at a
  rw [Matrix.map_apply,Matrix.mul_apply,Matrix.one_apply]
  change ((∑ k : Fin s, entry l (r k.val) (z i.val) * wit s w l k.val j.val : ℤ) : ZMod p) = _
  rw [← ZMod.intCast_mod,a]
  simp [Fin.val_inj]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.check_sound
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
