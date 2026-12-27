import FourThreePair

/-! # A rank contribution invisible after symmetrization

The independent images below vanish after adding the transposed first
two slots. Their number is the number of positive pairs i < j with
i + j = n. This part of the lower bound holds at every weight.
-/
namespace TasakaFour
noncomputable section
open Slots Finset LinearMap Module BrownThree
variable {n : ℕ}

def symFront (n : ℕ) : range (lieMap n) →ₗ[ℚ] Rows n :=
  (LinearMap.id + A n).comp (range (lieMap n)).subtype

def symRank (n : ℕ) : ℕ := finrank ℚ (range (symFront n))

namespace ThreePair

abbrev Index (n : ℕ) := Fin ((n-1)/2)
def lo (k : Index n) := k.val+1
def hi (k : Index n) := n - lo k

theorem lt (k l : Index n) : lo k < hi l := by
  have := k.isLt
  have := l.isLt
  unfold hi lo
  omega

theorem sum (k : Index n) : lo k + hi k = n := by
  have := lt k k
  unfold hi at *
  omega

theorem hi_inj : Function.Injective (hi (n:=n)) := by
  intro k l h
  have eq := sum k
  have eq' := sum l
  apply Fin.ext
  unfold lo at eq eq'
  omega

def row (k : Index n) := C₄ n (bracket (sum k))

def spot (k : Index n) : Quad n := ⟨0,hi k,0,lo k,by have := sum k; omega⟩

theorem row_at (k l : Index n) :
    row k (spot l) =
      if k = l then beta (hi k) 0 (hi k) * beta (lo k) 0 (lo k) else 0 := by
  rw [row,C_bracket]
  simp only [spot,zero_add,ite_eq_right (lt k l).ne',sub_zero]
  by_cases h : k = l
  · subst l; simp
  · rw [ite_eq_right (fun e => h (hi_inj e.symm)),ite_eq_right h]

theorem row_independent (n : ℕ) : LinearIndependent ℚ (row (n:=n)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw k
  have e := congrFun hw (spot k)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row_at,Pi.zero_apply,mul_ite,
    mul_zero,sum_ite_eq',mem_univ,ite_true] at e
  have h₁ : hi k ≠ 0 := (Nat.zero_le _ |>.trans_lt (lt k k)).ne'
  have h₂ : lo k ≠ 0 := Nat.succ_ne_zero _
  exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero (unit_beta_ne h₁) (unit_beta_ne h₂))

theorem row_mem (k : Index n) : row k ∈ range (lieMap n) :=
  ⟨⟨bracket (sum k),bracket_primitive (sum k)⟩,rfl⟩

def vector (k : Index n) : ker (symFront n) :=
  ⟨⟨row k,row_mem k⟩,by
    apply mem_ker.mpr
    change row k + A n (row k) = 0
    rw [row,C_bracket_flip,add_neg_cancel]⟩

theorem vector_independent (n : ℕ) : LinearIndependent ℚ (vector (n:=n)) := by
  apply LinearIndependent.of_comp ((range (lieMap n)).subtype.comp (ker (symFront n)).subtype)
  exact row_independent n

end ThreePair

theorem sym_null_lower (n : ℕ) : (n-1)/2 ≤ finrank ℚ (ker (symFront n)) := by
  simpa only [ThreePair.Index,Fintype.card_fin] using
    (ThreePair.vector_independent n).fintype_card_le_finrank

theorem sym_lower (n : ℕ) : symRank n + (n-1)/2 ≤ lieRank n := by
  have e : symRank n + finrank ℚ (ker (symFront n)) = lieRank n :=
    finrank_range_add_finrank_ker (symFront n)
  exact (Nat.add_le_add_left (sym_null_lower n) (symRank n)).trans_eq e

/-- Sufficient lower bound on the symmetrized image. -/
def SymLower (n : ℕ) : Prop :=
  (n+3).choose 3 + 2*(countSqr n + countDiag n) ≤
    4*(symRank n + (n-1)/2 + countOOS n) + countPal n

theorem sym_upper (n : ℕ) :
    4*(symRank n + (n-1)/2 + countOOS n) + countPal n ≤
      (n+3).choose 3 + 2*(countSqr n + countDiag n) := by
  have := sym_lower n
  have := lie_upper n
  omega

theorem iso_of_sym_lower (h : SymLower n) : TasakaSpec.IsomorphismAt (2*n+12) := by
  apply (lower_iff_iso n).mp
  have := sym_lower n
  unfold SymLower at h
  unfold LieLower
  omega

#print axioms TasakaFour.ThreePair.row_independent
#print axioms TasakaFour.sym_lower
#print axioms TasakaFour.iso_of_sym_lower
end
end TasakaFour
