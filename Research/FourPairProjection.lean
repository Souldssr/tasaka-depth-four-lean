import FourLieDimension

/-! # Two commuting projections onto two-letter periods -/
namespace TasakaFour
noncomputable section
open LinearMap Module Finset
variable {n k l : ℕ}

def periodDim (n : ℕ) := finrank ℚ (ker (pairRows n).vecMulLinear)

namespace DisjointPairs

abbrev Fam := (k : ℕ) → Module.End ℚ (Head k → ℚ)

def pr : Fam := fun k =>
  let p := ker (pairRows k).vecMulLinear
  p.subtype.comp p.subtype.leftInverse

theorem isProj_pr (k : ℕ) : IsProj (ker (pairRows k).vecMulLinear) (pr k) where
  map_mem v := ((ker (pairRows k).vecMulLinear).subtype.leftInverse v).property
  map_id v hv := by
    let p := ker (pairRows k).vecMulLinear
    exact congrArg Subtype.val (leftInverse_apply_of_inj p.ker_subtype (⟨v,hv⟩ : p))

private def applyFirst (p : Fam) (r : Rows n) : Rows n :=
  (glue (n := n) fun k _ h i j => p k (fun u => r (join4 h u j)) i).choose

private theorem first_eval (p : Fam) (h : k+l=n) (r : Rows n) (i : Head k) (j : Head l) :
    applyFirst p r (join4 h i j) = p k (fun u => r (join4 h u j)) i :=
  (glue (n := n) fun k _ h i j => p k (fun u => r (join4 h u j)) i).choose_spec k l h i j

def projA (n : ℕ) : Module.End ℚ (Rows n) where
  toFun := applyFirst pr
  map_add' r t := by
    apply join_ext
    intro k l h i j
    rw [first_eval,Pi.add_apply,first_eval,first_eval]
    exact congrFun (map_add (pr k) (fun u => r (join4 h u j)) (fun u => t (join4 h u j))) i
  map_smul' c r := by
    apply join_ext
    intro k l h i j
    rw [first_eval, RingHom.id_apply, Pi.smul_apply,first_eval]
    exact congrFun (map_smul (pr k) c (fun u => r (join4 h u j))) i

def projD (n : ℕ) : Module.End ℚ (Rows n) :=
  (halfTurn n).comp ((projA n).comp (halfTurn n))

def projBoth (n : ℕ) : Module.End ℚ (Rows n) := (projA n).comp (projD n)

theorem eval_A (h : k+l=n) (r : Rows n) (i : Head k) (j : Head l) :
    projA n r (join4 h i j) = pr k (fun u => r (join4 h u j)) i := first_eval pr h r i j

theorem eval_D (h : k+l=n) (r : Rows n) (i : Head k) (j : Head l) :
    projD n r (join4 h i j) = pr l (fun u => r (join4 h i u)) j :=
  eval_A ((Nat.add_comm l k).trans h) (halfTurn n r) j i

theorem isProj_A (n : ℕ) : IsProj (firstSpace n) (projA n) where
  map_mem r := by
    apply mem_ker.mpr
    apply join_ext
    intro k l h i j
    rw [first_block]
    simp only [eval_A]
    exact congrFun (mem_ker.mp ((isProj_pr k).map_mem (fun u => r (join4 h u j)))) i
  map_id r hr := by
    apply join_ext
    intro k l h i j
    rw [eval_A]
    apply congrFun ((isProj_pr k).map_id (fun u => r (join4 h u j)) _)
    apply mem_ker.mpr
    funext u
    rw [← first_block,show firstOp n r = 0 from hr]
    rfl

theorem expand {ι : Type} [Fintype ι] [DecidableEq ι] (p : Module.End ℚ (ι → ℚ))
    (v : ι → ℚ) (i : ι) : p v i = ∑ k, v k * p (Pi.single k 1) i := by
  have e : v = ∑ k, v k • (Pi.single k (1 : ℚ)) := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

theorem proj_commute (r : Rows n) : projA n (projD n r) = projD n (projA n r) := by
  apply join_ext
  intro k l h i j
  simp only [eval_A,eval_D]
  rw [expand (pr k),expand (pr l) (fun u => pr k (fun v => r (join4 h v u)) i)]
  conv_lhs => arg 2; ext u; lhs; rw [expand]
  conv_rhs => arg 2; ext u; lhs; rw [expand]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem both_half (r : Rows n) :
    halfTurn n (projBoth n r) = projBoth n (halfTurn n r) :=
  congrArg (halfTurn n) (proj_commute r)

def fixed (n : ℕ) := firstSpace n ⊓ ker (halfTurn n - LinearMap.id)

def symProj (n : ℕ) : Module.End ℚ (Rows n) :=
  (2⁻¹:ℚ) • (projBoth n + (halfTurn n).comp (projBoth n))

theorem isProj_sym (n : ℕ) : IsProj (fixed n) (symProj n) where
  map_mem r := by
    have m (s : Rows n) : projBoth n s ∈ firstSpace n := (isProj_A n).map_mem _
    simp only [symProj,LinearMap.smul_apply,LinearMap.add_apply,comp_apply]
    constructor
    · rw [both_half]
      exact (firstSpace n).smul_mem _ ((firstSpace n).add_mem (m r) (m _))
    · apply mem_ker.mpr
      rw [LinearMap.sub_apply,id_apply,map_smul,map_add,half_half,
        add_comm,sub_self]
  map_id r hr := by
    have h : halfTurn n r = r := sub_eq_zero.mp (mem_ker.mp hr.2)
    have a := (isProj_A n).map_id r hr.1
    have b : projBoth n r = r := by
      simp only [projBoth,projD,comp_apply,h,a]
    rw [symProj,LinearMap.smul_apply,LinearMap.add_apply,comp_apply,b,h,← two_smul ℚ,
      inv_smul_smul₀ (by norm_num)]

def fixedEquiv (n : ℕ) : ker (nestedPeriods n) ≃ₗ[ℚ] fixed n where
  toFun a := ⟨a.val.val, a.val.property, mem_ker.mpr
    (sub_eq_zero.mpr ((nested_kernel a.val).mp a.property))⟩
  invFun a := ⟨⟨a.val,a.property.1⟩,(nested_kernel _).mpr
    (sub_eq_zero.mp (mem_ker.mp a.property.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

#print axioms TasakaFour.DisjointPairs.isProj_sym
end DisjointPairs
end
end TasakaFour
