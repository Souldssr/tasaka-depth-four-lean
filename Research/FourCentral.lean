import FourFar
import FourGap

/-! # Moving the top commutator through both other letters

The two outside differences solve homogeneous two-letter equations
off the initial segment. Their difference has a gap in its support.
The Pascal argument recovers it when the complementary total is large.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {g t n m b c : ℕ} {q : Tensor}

theorem two_gap (f : Slice) (hs : 3*g+2 ≤ t)
    (mid : ∀ i j, g < i → g < j → f i j = 0)
    (eq : ∀ i j, g < i → two f i j = 0) :
    ∀ i j, i+j=t → f i j = 0 := by
  have sym : ∀ i j, i+j=t → f i j = f j i := by
    refine gap_diagonal (g := g) f t ?_ ?_
    · intro i j ht hi ne
      refine ⟨?_,by omega⟩
      by_contra! he
      exact ne ((mid i j he (by omega)).trans (mid j i (by omega) he).symm)
    · intro k h₁ h₂ hk
      have e := eq (t-k) k (by omega)
      rw [two_eq,mid _ _ (by omega) h₁,zero_add,show t-k+k=t by omega] at e
      exact e
  have z (i j : ℕ) (ht : i+j=t) (hi : g < i) : f i j = 0 := by
    have e := eq i j hi
    rw [two_eq,ht,pair_sym sym,add_zero] at e
    exact e
  intro i j ht
  by_cases hi : g < i
  · exact z i j ht hi
  exact (sym i j ht).trans (z j i (by omega) (by omega))

theorem central_pair (he : Equation n q) (hb : Box n m q) (h : Above q (b+c))
    (hs : 3*min b c+5 ≤ t) (i j : ℕ) (hij : i+j=t) :
    diffL q b c i j = between q b c i j ∧ between q b c i j = diffR q b c i j := by
  let f : Slice := fun x y => diffL q b c x y - diffR q b c x y
  have z : f i j = 0 := by
    refine two_gap (g := min b c+1) f (by omega : 3*(min b c+1)+2 ≤ t) ?_ ?_ i j hij
    · intro x y hx hy
      exact sub_eq_zero.mpr ((far_left he hb h hx y).trans (far_right he hb h hy x))
    · intro x y hx
      have e : two f x y = two (diffL q b c) x y - two (diffR q b c) x y := by
        unfold two f
        rw [jump_sub]
        ring
      rw [e,two_farL he hb h hx y,two_farR he hb h hx y,sub_zero]
  have same : diffL q b c i j = diffR q b c i j := sub_eq_zero.mp z
  by_cases hi : min b c+1 < i
  · have e := far_left he hb h hi j
    exact ⟨e,e.symm.trans same⟩
  · have e := far_right he hb h (a := j) (by omega) i
    exact ⟨same.trans e.symm,e⟩

#print axioms TasakaFour.Column.central_pair
end
end TasakaFour.Column
