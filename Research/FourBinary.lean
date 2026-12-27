import FourSymRank

/-! # Symmetrization in three letters

On the image of a primitive tensor this has the same rank as adding
the transposed first two slots. It can be computed by binary operators
alone, with one common slot.
-/
namespace TasakaFour.Sym
noncomputable section
open Slots LinearMap Module Finset BrownThree
variable {n : ℕ}

def triple (n : ℕ) : Module.End ℚ (Rows n) :=
  LinearMap.id + A n + B n + (A n).comp (B n) + (B n).comp (A n) +
    (A n).comp ((B n).comp (A n))

theorem triple_apply (r : Rows n) (u : Quad n) :
    triple n r u =
      r u + r (flip n u) + r (switch23 n u) + r (switch23 n (flip n u)) +
      r (flip n (switch23 n u)) + r (flip n (switch23 n (flip n u))) := rfl

theorem B_apply (r : Rows n) (u : Quad n) : B n r u = r (switch23 n u) := rfl

theorem triple_A (r : Rows n) : triple n (A n r) = triple n r := by
  funext u
  simp only [triple_apply,A_apply,flip,switch23,Equiv.coe_fn_mk]
  ring!

theorem triple_B (r : Rows n) : triple n (B n r) = triple n r := by
  funext u
  simp only [triple_apply,B_apply,flip,switch23,Equiv.coe_fn_mk]
  ring!

theorem A_H (r : Rows n) : A n (H n r) = -H n r := by
  funext u
  rw [A_apply]
  change ∑ j, r j * left n j (flip n u) = -∑ j, r j * left n j u
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  simp only [left,Matrix.of_apply,flip,Equiv.coe_fn_mk,beta]
  split <;> ring

theorem B_D (r : Rows n) : B n (D n r) = -D n r := by
  funext u
  rw [B_apply]
  change ∑ j, r j * mid n j (switch23 n u) = -∑ j, r j * mid n j u
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  simp only [mid,Matrix.of_apply,switch23,Equiv.coe_fn_mk,beta]
  split <;> ring

theorem triple_H (r : Rows n) : triple n (H n r) = 0 := by
  have e := triple_A (H n r)
  rw [A_H,map_neg] at e
  funext u
  have h := congrFun e u
  simp only [Pi.neg_apply] at h
  exact neg_eq_self.mp h

theorem triple_D (r : Rows n) : triple n (D n r) = 0 := by
  have e := triple_B (D n r)
  rw [B_D,map_neg] at e
  funext u
  have h := congrFun e u
  simp only [Pi.neg_apply] at h
  exact neg_eq_self.mp h

/-- The binary E matrix in positions 1 and 4, by conjugating the last two. -/
def pair14 (n : ℕ) : Module.End ℚ (Rows n) :=
  (A n).comp ((B n).comp ((X n).vecMulLinear.comp ((B n).comp (A n))))

/-- The binary E matrix in positions 2 and 4. -/
def pair24 (n : ℕ) : Module.End ℚ (Rows n) :=
  (B n).comp ((X n).vecMulLinear.comp (B n))

theorem pair14_apply (r : Rows n) :
    pair14 n r = r + A n (B n (F n (B n (A n r)))) := by
  have e : A n (B n (B n (A n r))) = r := rfl
  simp only [pair14,comp_apply,X_eq,map_add,e]

theorem pair24_apply (r : Rows n) :
    pair24 n r = r + B n (F n (B n r)) := by
  have e : B n (B n r) = r := rfl
  simp only [pair24,comp_apply,X_eq,map_add,e]

theorem triple_Z (r : Rows n) :
    triple n ((Z n).vecMulLinear r) = triple n (pair14 n r) := by
  rw [Z_eq,T_eq,pair14_apply]
  simp only [map_add,triple_H,triple_D,add_zero,triple_A,triple_B]

theorem triple_pair14_D (r : Rows n) : triple n (pair14 n (D n r)) = 0 := by
  rw [pair14_apply,map_add,triple_D,zero_add,triple_A,triple_B,BA_D,← H_F,triple_H]

theorem triple_pair14_B (r : Rows n) :
    triple n (pair14 n (B n r)) = triple n (pair14 n r) := by
  have e : B n (A n (B n r)) = A n (B n (A n r)) := rfl
  simp only [pair14,comp_apply,triple_A,triple_B,e,← A_X]

theorem triple_ZY (r : Rows n) :
    triple n ((Z n).vecMulLinear ((Y n).vecMulLinear r)) =
      triple n (pair14 n (pair24 n r)) := by
  rw [triple_Z,Y_eq,pair24_apply]
  simp only [map_add,triple_pair14_D,add_zero,triple_pair14_B]

theorem triple_C (r : Rows n) :
    triple n (C₄ n r) = triple n (pair14 n (pair24 n ((X n).vecMulLinear r))) := by
  rw [C₄_apply,triple_ZY]

end
end TasakaFour.Sym
