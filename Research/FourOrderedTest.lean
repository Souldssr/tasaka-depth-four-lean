import FourBracketRank

/-!
# Sampling one linear expression per strictly increasing triple

The number of these tests is exactly the conjectural nullity.
The unsorted remaining letter may lie anywhere in the word.
-/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree LinearMap Module
variable {n : ℕ}

abbrev Gaps (t : ℕ) := (j : Fin (t+1)) × Fin ((t-2*j.val)/3)
abbrev Ordered (n : ℕ) := (a : Head n) × Gaps (n-a.val)

theorem card_gaps (t : ℕ) : Fintype.card (Gaps t) = countOS t := by
  unfold Gaps
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => (t-2*i)/3),countOS]
  apply sum_congr rfl
  intro j _
  rw [sum_boole]
  have e : (Finset.range (t+1)).filter (fun c => 2*j+3*c+3 ≤ t) = Finset.range ((t-2*j)/3) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e,card_range,Nat.cast_id]

theorem card_ordered (n : ℕ) : Fintype.card (Ordered n) = countOOS n := by
  unfold Ordered
  rw [Fintype.card_sigma,countOOS]
  simp only [card_gaps]

def orderWord (u : Ordered n) : Quad n :=
  let a := u.1.val
  let j := u.2.1.val
  let b := u.2.2.val
  ⟨a,b,b+j+1,n-(a+2*b+j+1),by
    have := u.2.2.isLt
    dsimp [a,j,b]
    omega⟩

theorem orderWord_lt (u : Ordered n) :
    (orderWord u).b < (orderWord u).c ∧ (orderWord u).c < (orderWord u).d := by
  have := u.2.2.isLt
  dsimp [orderWord]
  omega

theorem orderWord_onto (v : Quad n) (h : v.b < v.c) (g : v.c < v.d) :
    ∃ u : Ordered n, orderWord u = v := by
  have := v.total
  let a : Head n := ⟨v.a,by omega⟩
  let j : Fin (n-a.val+1) := ⟨v.c-v.b-1,by dsimp [a]; omega⟩
  refine ⟨⟨a,j,⟨v.b,by dsimp [j,a]; omega⟩⟩,?_⟩
  apply Quad.ext <;> dsimp [orderWord,a,j] <;> omega

def orderTest (E : Module.End ℚ (Rows n)) : Rows n →ₗ[ℚ] (Ordered n → ℚ) where
  toFun q u := E q (orderWord u)
  map_add' q r := by funext u; simp
  map_smul' x q := by funext u; simp

theorem orderTest_zero (E : Module.End ℚ (Rows n)) (q : Rows n) :
    orderTest E q = 0 ↔ ∀ v : Quad n, v.b < v.c → v.c < v.d → E q v = 0 := by
  constructor
  · intro h v a b
    obtain ⟨u,rfl⟩ := orderWord_onto v a b
    exact congrFun h u
  · intro h
    funext u
    exact h _ (orderWord_lt u).1 (orderWord_lt u).2

theorem order_sufficient (E : Module.End ℚ (Rows n))
    (h : ∀ q : Rows n, Vanishes (Z n) q →
      (∀ v : Quad n, v.b < v.c → v.c < v.d → E q v = 0) → q = 0) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  let f := (orderTest E).domRestrict (ker (Z n).mulVecLin)
  have inj : Function.Injective f := by
    intro q r eq
    apply sub_eq_zero.mp
    apply Subtype.ext
    refine h (q-r).val (vanishes_iff.mpr (mem_ker.mp (q-r).property)) ?_
    apply (orderTest_zero E _).mp
    exact (map_sub f q r).trans (sub_eq_zero.mpr eq)
  have d := finrank_le_finrank_of_injective inj
  rw [finrank_pi,card_ordered] at d
  apply (isomorphism_iff_rank n).mpr
  have e := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at e
  exact le_antisymm (upper_bound n) (e ▸ Nat.add_le_add_left d _)

#print axioms TasakaFour.Column.card_ordered
#print axioms TasakaFour.Column.order_sufficient
end
end TasakaFour.Column
