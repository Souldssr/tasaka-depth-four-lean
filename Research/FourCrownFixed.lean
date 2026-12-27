import FourCrownCheck
import FourCrownCover
import FourDoubleCriterion

/-! When only one homogeneous degree is needed we use a single matrix at
exponent zero. This certificate does not assert uniformity in the exponent. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Fixed

def check (p s : ℕ) (r : ℕ → Mode) (z : ℕ → Point) (w : ℕ) : Bool :=
  Packed.test (fun i => Packed.test (fun j =>
    (sumZ (fun k => entry 0 (r k) (z i) * wit s (fun _ => w) 0 k j) s % (p : ℤ) ==
      if i = j then (1 : ℤ) else 0)) s) s

variable {p s : ℕ} {r : ℕ → Mode} {z : ℕ → Point} {w : ℕ}

theorem sound (c : check p s r z w = true) :
    ∃ W : Matrix (Fin s) (Fin s) ℤ,
      (block 0 (fun j => r j.val) (fun i => z i.val) * W).map (Int.castRingHom (ZMod p)) = 1 := by
  refine ⟨Matrix.of (fun i j => wit s (fun _ => w) 0 i.val j.val), ?_⟩
  ext i j
  have a := Packed.test_ok (Packed.test_ok c i.val i.isLt) j.val j.isLt
  rw [beq_iff_eq,sumZ_eq] at a
  rw [Matrix.map_apply,Matrix.mul_apply,Matrix.one_apply]
  change ((∑ k : Fin s, entry 0 (r k.val) (z i.val) * wit s (fun _ => w) 0 k.val j.val : ℤ) :
    ZMod p) = _
  rw [← ZMod.intCast_mod,a]
  simp [Fin.val_inj]

theorem injective (hp : 1 < p) (c : check p s r z w = true) (a : Fin s → ℂ)
    (h : Residue (expansion 0 (fun j => r j.val) a)) : a = 0 := by
  have : Fact (1 < p) := ⟨hp⟩
  obtain ⟨W,b⟩ := sound c
  let A := block 0 (fun j : Fin s => r j.val) (fun i => z i.val)
  have nz : A.det ≠ 0 := by
    intro v
    have e := (Int.castRingHom (ZMod p)).map_det (A * W)
    rw [RingHom.mapMatrix_apply,b,Matrix.det_one,Matrix.det_mul,v,zero_mul,map_zero] at e
    exact zero_ne_one e
  have u : (A.map (Int.castRingHom ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    change (A.det : ℂ) ≠ 0
    exact_mod_cast nz
  apply Matrix.eq_zero_of_mulVec_eq_zero u
  funext i
  change (∑ j : Fin s, (entry 0 (r j.val) (z i.val) : ℂ) * a j) = 0
  simp only [cast_entry]
  rw [← test_sum 0 (fun j : Fin s => r j.val) a,test_eq,h.sum,mul_zero]

theorem kill {k : ℕ} (hp : 1 < p) (c : check p s r z w = true)
    (u : Covers k (fun j : Fin s => r j.val)) {g : Tri}
    (b : Grade k g) (h : Residue g) : g = 0 := by
  obtain ⟨a,rfl⟩ := u.span b
  rw [injective hp c a h]
  funext t x y
  simp [expansion]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Fixed.kill
end Fixed
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
