import FourLiePairing

/-! # A necessary equation for the bracket column alone

Transposing the four-letter Brown product and then taking brackets
annihilates all bracket columns. This uses preservation of primitives.
-/
namespace TasakaFour.Column
noncomputable section
open Finset LinearMap
variable {n : ℕ}

theorem dynkin_pair (v q : Rows n) :
    v ⬝ᵥ allBrackets n q = dynkin v ⬝ᵥ q := by
  have e : v = ∑ i, v i • (Pi.single i 1 : Rows n) := by
    funext u
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← dynkinOp_apply,show dynkinOp n v =
      ∑ i, v i • dynkin (Pi.single i 1) from by
        calc
          _ = dynkinOp n (∑ i, v i • (Pi.single i 1 : Rows n)) := congrArg _ e
          _ = _ := by simp only [map_sum,map_smul,dynkinOp_apply]]
  rw [sum_dotProduct]
  simp only [smul_dotProduct,dynkin_eval,smul_eq_mul]
  rfl

def brownColumn (n : ℕ) : Module.End ℚ (Rows n) :=
  (X n).mulVecLin.comp ((Y n).mulVecLin.comp (Z n).mulVecLin)

theorem brown_pair (v q : Rows n) :
    v ⬝ᵥ brownColumn n q = C₄ n v ⬝ᵥ q := by
  change v ⬝ᵥ Matrix.mulVec (X n) (Matrix.mulVec (Y n) (Matrix.mulVec (Z n) q)) = _
  rw [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec]
  rfl

theorem brown_bracket_zero {q : Rows n} (h : Vanishes (Z n) q) :
    allBrackets n (brownColumn n (allBrackets n q)) = 0 := by
  funext u
  rw [← dynkin_eval,brown_pair,dynkin_pair]
  let r := dynkin (Pi.single u (1:ℚ) : Rows n)
  obtain ⟨hc,hp⟩ := dynkin_primitive (Pi.single u (1:ℚ) : Rows n)
  change dynkin (C₄ n r) ⬝ᵥ q = 0
  have eq : dynkin (C₄ n r) = (4:ℚ) • C₄ n r := by
    unfold dynkin
    rw [cut_C₄,pairs_C₄]
    dsimp [r]
    rw [hc,hp]
    simp
  have z : brownColumn n q = 0 := by
    simp only [brownColumn,comp_apply,vanishes_iff.mp h,map_zero]
  rw [eq,smul_dotProduct,← brown_pair,z,dotProduct_zero,smul_zero]

#print axioms TasakaFour.Column.dynkin_pair
#print axioms TasakaFour.Column.brown_bracket_zero
end
end TasakaFour.Column
