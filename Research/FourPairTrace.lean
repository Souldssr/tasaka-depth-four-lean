import FourPairProjection

/-! # Trace of pair exchange and the symmetric-square correction -/
namespace TasakaFour
noncomputable section
open LinearMap Module Finset BrownThree
variable {n k l : ℕ}

def firstEquiv (n : ℕ) : firstSpace n ≃ₗ[ℚ] ker (X n).vecMulLinear where
  toFun r := ⟨halfTurn n r.val,by
    rw [mem_ker,← half_first,show firstOp n r.val = 0 from r.property,map_zero]⟩
  invFun r := ⟨halfTurn n r.val,by
    apply mem_ker.mpr
    rw [firstOp_eq,half_half,mem_ker.mp r.property,map_zero]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_firstSpace (n : ℕ) : finrank ℚ (firstSpace n) = countOOS n := by
  rw [(firstEquiv n).finrank_eq,← (halfEquiv n).finrank_eq,dim_W₄]

namespace DisjointPairs

private abbrev splitIndex (n : ℕ) := Σ k : Head n, Head k.val × Head (n-k.val)

private def merge (n : ℕ) (v : splitIndex n) : Quad n :=
  join4 (by have := v.1.isLt; omega : v.1.val + (n-v.1.val) = n) v.2.1 v.2.2

private theorem merge_bijective (n : ℕ) : Function.Bijective (merge n) := by
  constructor
  · rintro ⟨k,i,j⟩ ⟨l,u,v⟩ h
    have hi : i.val = u.val := congrArg Quad.a h
    have hj : j.val = v.val := congrArg Quad.c h
    have ht : k.val - i.val = l.val - u.val := congrArg Quad.b h
    have : k = l := Fin.ext (by omega)
    subst l
    rw [Fin.ext hi,Fin.ext hj]
  · intro u
    have := u.total
    let k : Head n := ⟨u.a+u.b,by omega⟩
    let i : Head k.val := ⟨u.a,by dsimp [k]; omega⟩
    let j : Head (n-k.val) := ⟨u.c,by dsimp [k]; omega⟩
    exact ⟨⟨k,i,j⟩,by apply Quad.ext <;> dsimp [merge,join4,k,i,j] <;> omega⟩

theorem trace_blocks (f : Module.End ℚ (Rows n)) :
    trace ℚ _ f = ∑ k : Head n, ∑ i : Head k.val, ∑ j : Head (n-k.val),
      f (Pi.single (join4 (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) i j) 1)
        (join4 (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) i j) := by
  rw [trace_entries]
  let eq := Equiv.ofBijective (merge n) (merge_bijective n)
  let g : Quad n → ℚ := fun i => f (Pi.single i 1) i
  change ∑ i, g i = _
  rw [← eq.sum_comp g]
  change ∑ x : Σ k : Head n, Head k.val × Head (n-k.val), g (merge n x) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem single_join (h : k+l=n) (i u : Head k) (j v : Head l) :
    (Pi.single (join4 h i j) 1 : Rows n) (join4 h u v) =
      ((Pi.single i 1 : Head k → ℚ) u) * ((Pi.single j 1 : Head l → ℚ) v) := by
  have e : join4 h u v = join4 h i j ↔ u = i ∧ v = j := by
    constructor
    · intro he
      exact ⟨Fin.ext (congrArg Quad.a he), Fin.ext (congrArg Quad.c he)⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [Pi.single_apply,e]
  by_cases h₁ : u = i <;> simp [h₁]

private theorem A_single (h : k+l=n) (i : Head k) (j : Head l) :
    projA n (Pi.single (join4 h i j) 1) (join4 h i j) = pr k (Pi.single i 1) i := by
  rw [eval_A]
  simp only [single_join,Pi.single_eq_same,mul_one]

private theorem both_single (h : k+l=n) (i u : Head k) (j v : Head l) :
    projBoth n (Pi.single (join4 h i j) 1) (join4 h u v) =
      pr k (Pi.single i 1) u * pr l (Pi.single j 1) v := by
  rw [projBoth,comp_apply,eval_A]
  simp only [eval_D,single_join]
  have e (x : Head k) :
      (fun y : Head l => (Pi.single i 1 : Head k → ℚ) x * (Pi.single j 1 : Head l → ℚ) y) =
        (Pi.single i 1 : Head k → ℚ) x • ((Pi.single j 1 : Head l → ℚ)) := rfl
  simp only [e,map_smul,Pi.smul_apply,smul_eq_mul]
  have e' (a : ℚ) : (fun x => (Pi.single i 1 : Head k → ℚ) x * a) = a • ((Pi.single i 1 : Head k → ℚ)) :=
    funext fun x => mul_comm _ _
  rw [e',map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

private theorem pr_trace (k : ℕ) : (∑ i, pr k (Pi.single i 1) i) = (periodDim k : ℚ) :=
  (trace_entries _).symm.trans (isProj_pr k).trace

private theorem both_other (h : k+l=n) (ne : k ≠ l) (i : Head k) (j : Head l) :
    halfTurn n (projBoth n (Pi.single (join4 h i j) 1)) (join4 h i j) = 0 := by
  have h' : l+k=n := (Nat.add_comm l k).trans h
  change projBoth n (Pi.single (join4 h i j) 1) (join4 h' j i) = 0
  have no (a : Head l) (b : Head k) : join4 h' a b ≠ join4 h i j := by
    intro g
    have ha : a.val = i.val := congrArg Quad.a g
    have hb : l-a.val = k-i.val := congrArg Quad.b g
    omega
  rw [projBoth,comp_apply,eval_A]
  simp only [eval_D,Pi.single_apply,no,ite_false]
  change pr l (fun _ => pr k 0 i) j = 0
  simp only [map_zero,Pi.zero_apply]
  exact congrFun (map_zero (pr l)) j

private theorem flip_trace (h : k+l=n) :
    (∑ i : Head k, ∑ j : Head l,
      halfTurn n (projBoth n (Pi.single (join4 h i j) 1)) (join4 h i j)) =
       if k = l then (periodDim k : ℚ) else 0 := by
  by_cases he : k = l
  · subst l
    rw [ite_eq_left rfl,← pr_trace]
    apply sum_congr rfl
    intro i _
    change ∑ j : Head k, projBoth n (Pi.single (join4 h i j) 1) (join4 h j i) = _
    simp only [both_single]
    have a := (isProj_pr k).map_id _ ((isProj_pr k).map_mem (Pi.single i 1))
    exact (expand _ _ _).symm.trans (congrFun a i)
  · simp [he,both_other h he]

theorem trace_A (n : ℕ) :
    trace ℚ _ (projA n) = ∑ k : Head n, (n-k.val+1:ℕ) * (periodDim k.val:ℚ) := by
  rw [trace_blocks]
  apply sum_congr rfl
  intro k _
  simp only [A_single,sum_const,card_univ,Head,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
    pr_trace]

theorem trace_both (n : ℕ) :
    trace ℚ _ (projBoth n) = ∑ k : Head n, (periodDim k.val : ℚ) * periodDim (n-k.val) := by
  rw [trace_blocks]
  simp only [both_single,← mul_sum,← sum_mul,pr_trace]

theorem trace_twist (n : ℕ) :
    trace ℚ _ ((halfTurn n).comp (projBoth n)) =
      ∑ k : Head n, if k.val = n-k.val then (periodDim k.val:ℚ) else 0 := by
  rw [trace_blocks]
  exact sum_congr rfl fun _ _ => flip_trace _

theorem sum_period (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (n-k+1) * periodDim k) = countOOS n := by
  have h := (isProj_A n).trace
  rw [dim_firstSpace,trace_A,Fin.sum_univ_eq_sum_range
    (fun k => ((n-k+1 : ℕ) : ℚ) * (periodDim k:ℚ))] at h
  exact_mod_cast h

private theorem cumulative (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), periodDim k = countOS n := by
  cases n with
  | zero =>
    have e := sum_period 0
    simpa [countOOS,Head] using e
  | succ n =>
    have e : countOOS (n+1) = countOS (n+1) + countOOS n := by
      unfold countOOS Head
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    have h := sum_period (n+1)
    rw [sum_range_succ,e,← sum_period n] at h
    have t (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        (n+1-k+1)*periodDim k = periodDim k + (n-k+1)*periodDim k := by
      have hk' := mem_range.mp hk
      rw [show n+1-k+1 = 1+(n-k+1) by omega,add_mul,one_mul]
    rw [sum_congr rfl t,sum_add_distrib,Nat.sub_self,zero_add,one_mul] at h
    rw [sum_range_succ]
    omega

end DisjointPairs

/-- Coefficient of the two-letter period space, with 3 represented by 0. -/
def periodsAt : ℕ → ℕ
  | 0 => 0
  | k+1 => countOS (k+1) - countOS k

theorem periodDim_eq (k : ℕ) : periodDim k = periodsAt k := by
  have e := DisjointPairs.cumulative k
  cases k with
  | zero => simpa [periodsAt,countOS] using e
  | succ k =>
    rw [sum_range_succ,DisjointPairs.cumulative] at e
    rw [periodsAt]
    omega

def countSqr (n : ℕ) := ∑ k : Head n, periodsAt k.val * periodsAt (n-k.val)

def countDiag (n : ℕ) := ∑ k : Head n, if k.val = n-k.val then periodsAt k.val else 0

open DisjointPairs in
theorem dim_nested_kernel (n : ℕ) :
    2 * finrank ℚ (ker (nestedPeriods n)) = countSqr n + countDiag n := by
  rw [(fixedEquiv n).finrank_eq]
  have e := (isProj_sym n).trace
  rw [symProj,map_smul,map_add,smul_eq_mul,trace_both,trace_twist] at e
  have h : (2:ℚ) * finrank ℚ (fixed n) = (countSqr n : ℚ) + countDiag n := by
    simp only [periodDim_eq] at e
    simp only [countSqr,countDiag,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
    linarith
  exact_mod_cast h

theorem dim_lieRelations (n : ℕ) :
    2 * finrank ℚ (lieRelations n) + countSqr n + countDiag n = 2 * countOOS n := by
  have h := finrank_range_add_finrank_ker (nestedPeriods n)
  rw [nested_range,dim_firstSpace] at h
  have := dim_nested_kernel n
  omega

#print axioms TasakaFour.dim_lieRelations
end
end TasakaFour
