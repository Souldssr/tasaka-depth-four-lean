import FourGate

/-! # Counting the tests on the first, second and last slots -/
namespace TasakaFour.Column
noncomputable section
open Finset Module LinearMap BrownThree
variable {l r n : ℕ}

abbrev Family := (k : ℕ) → Matrix (Idx k) (Idx k) ℚ

abbrev Obstruction (M : Family) (l : ℕ) :=
  (i : Head l) → Coeff (l-i.val) ⧸ range (M (l-i.val)).vecMulLinear

abbrev Target (l r : ℕ) := Obstruction W l × Obstruction U l × Rows r

theorem dim_obstruction (M : Family)
    (e : ∀ k, finrank ℚ (ker (M k).vecMulLinear) = countOS k) (l : ℕ) :
    finrank ℚ (Obstruction M l) = countOOS l := by
  unfold Obstruction countOOS
  rw [finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  have h := (range (M (l-i.val)).vecMulLinear).finrank_quotient_add_finrank
  have t := finrank_range_add_finrank_ker (M (l-i.val)).vecMulLinear
  rw [e] at t
  exact Nat.add_right_cancel (h.trans ((add_comm _ _).trans t).symm)

theorem dim_target (l r : ℕ) :
    finrank ℚ (Target l r) = 2*countOOS l + (r+3).choose 3 := by
  have e : ∀ k, finrank ℚ (ker (U k).vecMulLinear) = countOS k := by
    intro k
    rw [Tasaka.ker_U,period_dimension]
  unfold Target Rows
  rw [finrank_prod,finrank_prod,dim_obstruction W Tasaka.ker_W_dimension,
    dim_obstruction U e,finrank_pi,card_Quad]
  omega

def lastIn (h : r ≤ n) (u : Quad r) : Quad n :=
  ⟨u.a,u.b,u.c,n-r+u.d,by have := u.total; omega⟩

def tests (h : l ≤ n) (hr : r ≤ n) : Rows n →ₗ[ℚ] Target l r where
  toFun q :=
    (fun i => (range (W (l-i.val)).vecMulLinear).mkQ (q ∘ firstIn h i),
     fun i => (range (U (l-i.val)).vecMulLinear).mkQ (q ∘ secondIn h i),
     q ∘ lastIn hr)
  map_add' x y := by
    apply Prod.ext
    · funext i
      exact map_add (range (W (l-i.val)).vecMulLinear).mkQ
        (x ∘ firstIn h i) (y ∘ firstIn h i)
    · apply Prod.ext
      · funext i
        exact map_add (range (U (l-i.val)).vecMulLinear).mkQ
          (x ∘ secondIn h i) (y ∘ secondIn h i)
      · rfl
  map_smul' c x := by
    apply Prod.ext
    · funext i
      exact map_smul (range (W (l-i.val)).vecMulLinear).mkQ c (x ∘ firstIn h i)
    · apply Prod.ext
      · funext i
        exact map_smul (range (U (l-i.val)).vecMulLinear).mkQ c (x ∘ secondIn h i)
      · rfl

theorem tests_zero {h : l ≤ n} {hr : r ≤ n} {q : Rows n} (ht : tests h hr q = 0) :
    testFirst h q ∧ testSecond h q ∧ ∀ u, q u ≠ 0 → u.d < n-r := by
  refine ⟨fun i => (Submodule.Quotient.mk_eq_zero _).mp
    (congrFun (congrArg Prod.fst ht) i),fun i => (Submodule.Quotient.mk_eq_zero _).mp
      (congrFun (congrArg (fun t => t.2.1) ht) i),?_⟩
  intro u hu
  by_contra! he
  let v : Quad r := ⟨u.a,u.b,u.c,u.d-(n-r),by have := u.total; omega⟩
  have e : lastIn hr v = u := by
    apply Quad.ext <;> dsimp [lastIn,v]
    omega
  exact hu (e ▸ (show q (lastIn hr v) = 0 from congrFun (congrArg (fun t => t.2.2) ht) v))

/-- Any failure of surjectivity leaves a nonzero column passing
all tests, provided the displayed inequality on their cost holds. -/
theorem exists_column (h : l ≤ n) (hr : r ≤ n)
    (hc : 2*countOOS l + (r+3).choose 3 ≤ countOOS n)
    (fail : ¬ TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ q : Rows n, q ≠ 0 ∧ Vanishes (Z n) q ∧ tests h hr q = 0 := by
  classical
  by_contra! hf
  let f := (tests h hr).domRestrict (ker (Z n).mulVecLin)
  have inj : Function.Injective f := by
    apply ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro q hq
    apply Subtype.ext
    by_contra ne
    exact hf q.val ne (vanishes_iff.mpr (mem_ker.mp q.property)) (mem_ker.mp hq)
  have hdim := finrank_le_finrank_of_injective inj
  rw [dim_target] at hdim
  have tot := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at tot
  apply fail
  apply (isomorphism_iff_rank n).mpr
  refine le_antisymm (upper_bound n) ?_
  rw [Matrix.rank]
  exact tot.symm.trans_le (Nat.add_le_add_left (hdim.trans hc) _)

#print axioms TasakaFour.Column.dim_target
#print axioms TasakaFour.Column.exists_column
end
end TasakaFour.Column
