import FourSideBounds

/-!
# Removing one dependent double bracket per pair of positive sums

We use the zero-input equation twice. First it removes the missing
coefficient in the first operation, then it removes the missing
coefficient in the second. This avoids choosing a basis in each
space of alternating pairs.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}

def both (f : Tensor) (a b c d : ℕ) : ℚ :=
  f a b c d - f b a c d - (f a b d c - f b a d c)

def cross (f : Tensor) (a b c d : ℕ) : ℚ := both f a b c d - both f c d a b

def moment (s : ℕ) (f : Tensor) : Slice := fun i j =>
  pair s s (fun a b => f a b i j)

theorem cross_swap (f : Tensor) (a b c d : ℕ) :
    cross f a b c d = -cross f c d a b := by unfold cross; ring

theorem cross_first (f : Tensor) (a b c d : ℕ) :
    cross f a b c d = -cross f b a c d := by unfold cross both; ring

theorem cross_last (f : Tensor) (a b c d : ℕ) :
    cross f a b c d = -cross f a b d c := by unfold cross both; ring

theorem pair_iff (f : Tensor) : PairZero f ↔ ∀ a b c d, cross f a b c d = 0 := by
  simp only [pairZero_iff,cross,both,diffL,sub_eq_zero]

theorem antisym (s : ℕ) (g : Slice) :
    pair s s (fun i j => g i j - g j i) = 2 * pair s s g := by
  rw [pair_skew,pair_skew s s g,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem complete (g : Slice) (z : ∀ s, pair s s g = 0)
    (h : ∀ i j, 0 < i → i < j → g i j = g j i) (a b : ℕ) : g a b = g b a := by
  have p : Band g (a+b) 0 0 := by
    intro i j _ l ne
    exact ⟨Nat.zero_le _,le_of_not_gt (fun u => ne (h i j u l))⟩
  apply p.initial _ a b rfl
  intro k hk
  rw [show k=0 by omega,Nat.sub_zero,z]

section
variable (hz : Vanishes (Z n) q)
include hz

theorem last_both (s a b : ℕ) :
    pair s s (both (values q) a b) = 0 := by
  have v (i j : ℕ) : pair s s (fun x y => values q i j x y) = 0 :=
    last_initial (equation_of_column hz) (unbounded_box q) i j s
  have h : pair s s (fun i j => values q a b i j - values q b a i j) = 0 := by
    have w := congrArg₂ (· - ·) (v a b) (v b a)
    simpa only [pair,mul_sub,sum_sub_distrib,sub_zero] using w
  exact (antisym s (fun i j => values q a b i j - values q b a i j)).trans
    (by rw [h,mul_zero])

theorem second_moment (s t : ℕ) : pair t t (moment s (values q)) = 0 := by
  have z (a b : ℕ) : pair t t (fun x y => values q a b x y) = 0 :=
    last_initial (equation_of_column hz) (unbounded_box q) a b t
  have e : pair t t (moment s (values q)) =
      pair s s (fun a b => pair t t (fun x y => values q a b x y)) := by
    simp only [moment,pair,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [e]
  simp only [z]
  simp [pair]

theorem moment_eq (s i j : ℕ)
    (h : ∀ a b, cross (values q) a b i j = 0) :
    moment s (values q) i j = moment s (values q) j i := by
  let g : Slice := fun a b => values q a b i j - values q a b j i
  have e : (fun a b => g a b - g b a) = both (values q) i j := by
    funext a b
    have w := sub_eq_zero.mp (h a b)
    unfold both at *
    unfold g
    linear_combination w
  have w := antisym s g
  rw [e,last_both hz] at w
  have z : pair s s g = 0 := by linarith
  apply sub_eq_zero.mp
  simpa only [pair,g,mul_sub,sum_sub_distrib,moment] using z

theorem cross_complete (h : ∀ a b i j, 0 < i → i < j → cross (values q) a b i j = 0) :
    PairZero (values q) := by
  have m (s a b : ℕ) : moment s (values q) a b = moment s (values q) b a :=
    complete _ (second_moment hz s) (fun i j hi ij => moment_eq hz s i j
      (fun x y => h x y i j hi ij)) a b
  apply (pair_iff _).mpr
  intro a b c d
  let g : Slice := fun i j =>
    values q a b i j - values q b a i j - (values q i j a b - values q i j b a)
  have e (i j : ℕ) : cross (values q) a b i j = g i j - g j i := by
    unfold g cross both
    ring
  have p (s : ℕ) : pair s s g = 0 := by
    have z (x y : ℕ) : pair s s (fun i j => values q x y i j) = 0 :=
      last_initial (equation_of_column hz) (unbounded_box q) x y s
    have w : pair s s g =
        pair s s (fun i j => values q a b i j) - pair s s (fun i j => values q b a i j) -
        (moment s (values q) a b - moment s (values q) b a) := by
      simp only [pair,moment,g,mul_sub,sum_sub_distrib]
    rw [w,z,z,m,sub_self,sub_self,sub_zero]
  rw [e]
  apply sub_eq_zero.mpr
  apply complete _ p _ c d
  intro i j hi ij
  exact sub_eq_zero.mp ((e i j).symm.trans (h a b _ _ hi ij))

end

#print axioms TasakaFour.Column.Curvature.last_both
#print axioms TasakaFour.Column.Curvature.second_moment
#print axioms TasakaFour.Column.Curvature.cross_complete

end
end TasakaFour.Column.Curvature
