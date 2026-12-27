import FourBinary

/-! # A sufficient lower bound involving only binary matrices and permutations -/
namespace TasakaFour.Sym
noncomputable section
open Slots LinearMap Module Finset
variable {n : ℕ}

theorem fullCut (w : range (lieMap n)) : cut n w.val = 0 := by
  obtain ⟨x,hx⟩ := w.property
  rw [← hx]
  change cut n (C₄ n x.val) = 0
  rw [cut_C₄,(mem_lie.mp x.property).1,map_zero]

theorem triple_primitive (r : Rows n) (h : cut n r = 0) :
    triple n r = -(lastFlip n (r + A n r)) := by
  funext u
  have e := congrFun h ((push3 n).symm u)
  have f := congrFun h ((push3 n).symm (flip n u))
  simp only [cut_apply,Pi.zero_apply] at e f
  simp only [triple_apply,lastFlip_apply,A_apply,Pi.add_apply,Pi.neg_apply,flip,push3,push4,switch23,
    half,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk] at e f ⊢
  linear_combination (norm := ring!) e+f

def binary (n : ℕ) : lieSpace n →ₗ[ℚ] Rows n :=
  (triple n).comp ((pair14 n).comp ((pair24 n).comp
    ((X n).vecMulLinear.comp (lieSpace n).subtype)))

def onImage (n : ℕ) : range (lieMap n) →ₗ[ℚ] Rows n :=
  (triple n).comp (range (lieMap n)).subtype

theorem binary_apply (r : lieSpace n) :
    binary n r = triple n (C₄ n r.val) := (triple_C r.val).symm

theorem range_binary (n : ℕ) : range (binary n) = range (onImage n) := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨⟨lieMap n w,w,rfl⟩,(binary_apply w).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨x,hx⟩ := w.property
    refine ⟨x,?_⟩
    rw [binary_apply]
    exact congrArg (triple n) hx

theorem ker_onImage (n : ℕ) : ker (onImage n) = ker (symFront n) := by
  ext w
  rw [mem_ker,mem_ker]
  change triple n w.val = 0 ↔ w.val + A n w.val = 0
  rw [triple_primitive _ (fullCut w),neg_eq_zero]
  constructor
  · intro e
    have : lastFlip n (lastFlip n (w.val + A n w.val)) = w.val + A n w.val := rfl
    rwa [e,map_zero,eq_comm] at this
  · intro e; rw [e,map_zero]

theorem rank_binary (n : ℕ) : finrank ℚ (range (binary n)) = symRank n := by
  rw [range_binary]
  have e := finrank_range_add_finrank_ker (onImage n)
  rw [ker_onImage] at e
  exact Nat.add_right_cancel (e.trans (finrank_range_add_finrank_ker (symFront n)).symm)

theorem binary_sufficient
    (h : (n+3).choose 3 + 2*(countSqr n + countDiag n) ≤
      4*(finrank ℚ (range (binary n)) + (n-1)/2 + countOOS n) + countPal n) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  rw [rank_binary] at h
  exact iso_of_sym_lower h

#print axioms TasakaFour.Sym.triple_C
#print axioms TasakaFour.Sym.rank_binary
#print axioms TasakaFour.Sym.binary_sufficient
end
end TasakaFour.Sym
