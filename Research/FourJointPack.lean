import FourCrownFixed

/-! Check all columns of a probe product at once. Each component has an
explicit no-carry bound. The inverse supplied to Lean is only a witness. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Joint
open TasakaFour.Packed
variable {p s k : ℕ} {r : ℕ → Mode} {z : ℕ → Point} {w : ℕ → ℕ}

def digit (p : ℕ) (a : ℤ) : ℕ := (a % (p:ℤ)).toNat

theorem digit_eq (hp : 1 < p) (a : ℤ) : (a : ZMod p) = (digit p a : ZMod p) := by
  have pos : (p:ℤ) ≠ 0 := by omega
  rw [digit,← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ pos),ZMod.intCast_mod]

def widen (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => widen x n + (x / 128^n % 128) * (2^24)^n

def row (s : ℕ) (w : ℕ → ℕ) (i : ℕ) := widen (w i) s &&& mask 24 127 s

def verify (p s : ℕ) (r : ℕ → Mode) (z : ℕ → Point) (w : ℕ → ℕ) : Bool :=
  decide (1 < p ∧ 1 + p*65535 < 2^24 ∧ s*(p*127) < 2^24) &&
  Packed.test (fun i => checkProduct 24 65535 p s i
    (sumUp (fun j => digit p (entry 0 (r j) (z i)) * row s w j) s)) s

theorem sound (c : verify p s r z w = true) :
    ∃ W : Matrix (Fin s) (Fin s) ℤ,
      (block 0 (fun j => r j.val) (fun i => z i.val) * W).map (Int.castRingHom (ZMod p)) = 1 := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨hp,hq,hb⟩,ht⟩ := c
  let v (j : Fin s) := row s w j.val
  have fits (j : Fin s) : Fits 24 127 s (v j) := by
    simp only [Fits,v,row,Nat.and_assoc,Nat.and_self]
  choose u hu hv using fun j => unpack (by decide : 0 < 24) (by decide : 127 < 2^24) (fits j)
  refine ⟨Matrix.of (fun i j => (u i j : ℤ)), ?_⟩
  ext i j
  let a (l : Fin s) := digit p (entry 0 (r l.val) (z i.val))
  have bound : ∑ l, a l * 127 < 2^24 := by
    apply lt_of_le_of_lt _ hb
    have e (l : Fin s) : a l ≤ p := by
      have g := Int.emod_lt_of_pos (entry 0 (r l.val) (z i.val)) (show 0 < (p:ℤ) by omega)
      unfold a digit
      omega
    have b := sum_le_sum (s:=univ) (fun l _ => Nat.mul_le_mul_right 127 (e l))
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using b
  have prod := test_ok ht i.val i.isLt
  rw [sumUp_eq] at prod
  simp only [Matrix.map_apply,Matrix.mul_apply,block,Matrix.of_apply,Int.cast_sum,
    Int.cast_mul,Int.coe_castRingHom,Int.cast_natCast,Matrix.one_apply]
  simp only [digit_eq hp]
  exact product_row (by decide : 0 < 24) hq a v bound u hu hv i prod hp j

theorem kill (c : verify p s r z w = true) (cov : Covers k (fun j : Fin s => r j.val))
    {g : Tri} (b : Grade k g) (h : Residue g) : g = 0 := by
  obtain ⟨a,rfl⟩ := cov.span b
  obtain ⟨W,d⟩ := sound c
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at c
  have : Fact (1 < p) := ⟨c.1.1⟩
  let A := block 0 (fun j : Fin s => r j.val) (fun i => z i.val)
  have nz : A.det ≠ 0 := by
    intro v
    have e := (Int.castRingHom (ZMod p)).map_det (A * W)
    rw [RingHom.mapMatrix_apply,d,Matrix.det_one,Matrix.det_mul,v,zero_mul,map_zero] at e
    exact zero_ne_one e
  have u : (A.map (Int.castRingHom ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    change (A.det : ℂ) ≠ 0
    exact_mod_cast nz
  have x : a = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero u
    funext i
    change (∑ j : Fin s, (entry 0 (r j.val) (z i.val) : ℂ) * a j) = 0
    simp only [cast_entry]
    rw [← test_sum 0 (fun j : Fin s => r j.val) a,test_eq,h.sum,mul_zero]
  rw [x]
  funext t x y
  simp [expansion]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Joint.kill
end Joint
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
