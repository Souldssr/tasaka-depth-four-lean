import FourEdge

/-!
# Insertion in adjacent pairs

The purpose of these identities is to prove the codomain assertion
without importing it as a hypothesis. Write H, D, F for the nonidentity
terms of the two-letter operators in slots 12, 23, 34. A and B swap
positions 12 and 23. Operators here are applied as functions to rows.
-/
namespace TasakaFour.Slots
noncomputable section
open BrownThree Finset
variable {n : ℕ}

def switch23 (n : ℕ) : Quad n ≃ Quad n where
  toFun u := ⟨u.a,u.c,u.b,u.d,by have := u.total; omega⟩
  invFun u := ⟨u.a,u.c,u.b,u.d,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def perm (e : Quad n ≃ Quad n) : Module.End ℚ (Rows n) where
  toFun p := p ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def A (n : ℕ) := perm (flip n)
def B (n : ℕ) := perm (switch23 n)
def rot (n : ℕ) := perm (push4 n)

def left (n : ℕ) : Matrix (Quad n) (Quad n) ℚ := Matrix.of fun u v =>
  if v.c = u.c ∧ v.d = u.d then beta u.a v.a v.b else 0
def mid (n : ℕ) : Matrix (Quad n) (Quad n) ℚ := Matrix.of fun u v =>
  if v.a = u.a ∧ v.d = u.d then beta u.b v.b v.c else 0
def right (n : ℕ) : Matrix (Quad n) (Quad n) ℚ := Matrix.of fun u v =>
  if v.a = u.a ∧ v.b = u.b then beta u.c v.c v.d else 0

def H (n : ℕ) := (left n).vecMulLinear
def D (n : ℕ) := (mid n).vecMulLinear
def F (n : ℕ) := (right n).vecMulLinear
def T (n : ℕ) : Module.End ℚ (Rows n) :=
  LinearMap.id + H n + (D n).comp (A n)

theorem T_eq (p : Rows n) : T n p = p + H n p + D n (A n p) := rfl

theorem X_eq (p : Rows n) : (X n).vecMulLinear p = p + F n p := by
  funext v
  simp [X,F,right,Matrix.vecMul,dotProduct,
    mul_add,sum_add_distrib,mul_ite]

private theorem shifted (e : Quad n ≃ Quad n) (p : Rows n)
    (M : Matrix (Quad n) (Quad n) ℚ) (v : Quad n) :
    M.vecMulLinear (perm e p) v = ∑ u, p u * M (e.symm u) v := by
  change (∑ u, p (e u) * M u v) = _
  simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun u => p u * M (e.symm u) v)

theorem Y_eq (p : Rows n) :
    (Y n).vecMulLinear p = p + D n p + F n (B n p) := by
  funext v
  simp only [Pi.add_apply,D,F,B,shifted]
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,Y,Matrix.of_apply,
    mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,
    right,mid,switch23,Equiv.coe_fn_symm_mk]

theorem Z_eq (p : Rows n) :
    (Z n).vecMulLinear p = T n p + F n (B n (A n p)) := by
  funext v
  have ba : B n (A n p) = perm (push3 n).symm p := rfl
  rw [ba,T_eq]
  simp only [Pi.add_apply,D,F,A,H,shifted]
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,Z,Matrix.of_apply,
    mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,
    left,right,mid,flip,push3,Equiv.coe_fn_symm_mk,Equiv.symm_symm,Equiv.coe_fn_mk]

theorem A_F (p : Rows n) : A n (F n p) = F n (A n p) := by
  funext v
  change (right n).vecMulLinear p (flip n v) = (right n).vecMulLinear (perm (flip n) p) v
  rw [shifted]
  change (∑ u, p u * right n u (flip n v)) = _
  apply sum_congr rfl
  intro u _
  dsimp only [right,Matrix.of_apply,flip,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  simp only [and_comm]

theorem BA_D (p : Rows n) :
    B n (A n (D n p)) = H n (B n (A n p)) := by
  funext v
  change (mid n).vecMulLinear p ((push3 n).symm v) =
    (left n).vecMulLinear (perm (push3 n).symm p) v
  rw [shifted]
  rfl

theorem rot_D (p : Rows n) :
    rot n (D n p) = F n (rot n p) := by
  funext v
  change (mid n).vecMulLinear p (push4 n v) =
    (right n).vecMulLinear (perm (push4 n) p) v
  rw [shifted]
  change (∑ u, p u * mid n u (push4 n v)) = _
  apply sum_congr rfl
  intro u _
  dsimp only [mid,right,Matrix.of_apply,push4,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  simp only [and_comm]

theorem rot_H (p : Rows n) :
    rot n (H n p) = D n (rot n p) := by
  funext v
  change (left n).vecMulLinear p (push4 n v) =
    (mid n).vecMulLinear (perm (push4 n) p) v
  rw [shifted]
  change (∑ u, p u * left n u (push4 n v)) = _
  apply sum_congr rfl
  intro u _
  dsimp only [mid,left,Matrix.of_apply,push4,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  simp only [and_comm]

theorem rot_T (p : Rows n) : rot n (T n p) = (Y n).vecMulLinear (rot n p) := by
  rw [T_eq,map_add,map_add,rot_H,rot_D,Y_eq]
  rfl

/-- The insertions in disjoint pairs commute. For a fixed input and output
there is at most one intermediate index in either product. -/
theorem commute_matrices (n : ℕ) : left n * right n = right n * left n := by
  ext u v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hu := u.total
  have hv := v.total
  by_cases h : u.a + u.b = v.a + v.b
  · let i : Quad n := ⟨v.a,v.b,u.c,u.d,by omega⟩
    let j : Quad n := ⟨u.a,u.b,v.c,v.d,by omega⟩
    rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · simp [left,right,i,j,mul_comm]
      · intro k _ e
        by_cases l : k.a = u.a ∧ k.b = u.b
        · have d : ¬ (v.c = k.c ∧ v.d = k.d) := fun t =>
            e (Quad.ext l.1 l.2 t.1.symm t.2.symm)
          simp [left,d]
        · simp [right,l]
      · simp
    · intro k _ e
      by_cases l : k.c = u.c ∧ k.d = u.d
      · have d : ¬ (v.a = k.a ∧ v.b = k.b) := fun t =>
          e (Quad.ext t.1.symm t.2.symm l.1 l.2)
        simp [right,d]
      · simp [left,l]
    · simp
  · apply Eq.trans (b:=0)
    · apply sum_eq_zero
      intro k _
      have := k.total
      by_cases l : k.c = u.c ∧ k.d = u.d
      · have d : ¬ (v.a = k.a ∧ v.b = k.b) := by omega
        simp [right,d]
      · simp [left,l]
    · symm
      apply sum_eq_zero
      intro k _
      have := k.total
      by_cases l : k.a = u.a ∧ k.b = u.b
      · have d : ¬ (v.c = k.c ∧ v.d = k.d) := by omega
        simp [left,d]
      · simp [right,l]

theorem H_F (p : Rows n) : H n (F n p) = F n (H n p) := by
  simp only [H,F,Matrix.vecMulLinear_apply,Matrix.vecMul_vecMul,commute_matrices]

end
end TasakaFour.Slots
