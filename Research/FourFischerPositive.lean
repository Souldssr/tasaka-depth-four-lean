import FourFischerMoment
import FourFischerReflect

/-!
# Strict positivity on the highest binary slice in sum and difference variables

Put X = u⁴vH, Y = u²v³H, Z = v⁵H. P averages the array and its signed reversal. The numerical estimate uses two completed squares.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

variable {σ : ℚ} {n m : ℕ} {a : Seq}

def mix (X Y Z : Seq) : Seq := fun k => 27*X k + 6*Y k - Z k

private theorem squares (p y z : ℚ) :
    720*p*p - 7*(6*y*y+z*z) ≤ 60*p*(27*p+6*y-z) := by
  nlinarith only [sq_nonneg (30*p+6*y-z),sq_nonneg (y+z)]

theorem projected (hs : σ^2=1) (n : ℕ) (X Y Z : Seq)
    (h : inner n X X ≤ 4*inner n (project σ n X) (project σ n X))
    (t : 6*inner n Y Y + inner n Z Z ≤ 20*inner n X X) :
    2*inner n X X ≤ 3*inner n (project σ n X) (project σ n (mix X Y Z)) := by
  let P := project σ n X
  have e : 720*inner n P P - 7*(6*inner n Y Y + inner n Z Z) ≤
      60*inner n P (mix P Y Z) := by
    unfold inner mix
    rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro k _
    have eq := mul_le_mul_of_nonneg_left (squares (P k) (Y k) (Z k)) (wt_pos n k).le
    linear_combination eq
  have u : inner n P (mix X Y Z) - inner n P (mix P Y Z) =
      27 * (inner n P X - inner n P P) := by
    unfold inner mix
    rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have v : inner n P P = inner n P X := project_pair hs n X X
  rw [project_pair hs]
  change 2*inner n X X ≤ 3*inner n P (mix X Y Z)
  change inner n X X ≤ 4*inner n P P at h
  linarith only [h,t,e,u,v]

def left (n : ℕ) (a : Seq) := up n 4 a
def right (n : ℕ) (a : Seq) := mix (up n 4 a) (up n 2 a) (up n 0 a)

theorem Cyclic.estimate (h : Cyclic n a) (hs : σ^2=1) (hm : 1 ≤ m) (hn : n=2*m+1) :
    2*inner (n+5) (left n a) (left n a) ≤
      3*inner (n+5) (project σ (n+5) (left n a)) (project σ (n+5) (right n a)) :=
  projected hs _ _ _ _ (project_lower hs (s:=m+3) (by omega) (h.centered.tilt_bound hm hn))
    (h.centered.multiple_bound hm hn)

theorem Cyclic.positive (h : Cyclic n a) (hs : σ^2=1) (hm : 1 ≤ m) (hn : n=2*m+1)
    (ne : ∃ k, k ≤ n ∧ a k ≠ 0) :
    0 < inner (n+5) (project σ (n+5) (left n a)) (project σ (n+5) (right n a)) := by
  obtain ⟨k,hk,hne⟩ := ne
  have p : 0 < inner (n+5) (left n a) (left n a) := by
    refine inner_pos ⟨k+4,by omega,?_⟩
    simpa only [left,up,ite_eq_left (show 4 ≤ k+4 ∧ k+4 ≤ n+4 by omega),
      Nat.add_sub_cancel] using hne
  linarith only [p,h.estimate hs hm hn]

theorem poly_left (n : ℕ) (a : Seq) (u v : ℚ) :
    poly (n+5) (left n a) u v = u^4*v*poly n a u v := by
  rw [left,poly_up 4 1 rfl,pow_one]

theorem poly_right (n : ℕ) (a : Seq) (u v : ℚ) :
    poly (n+5) (right n a) u v = (9*u^2-v^2)*(3*u^2+v^2)*v*poly n a u v := by
  have e : poly (n+5) (right n a) u v =
      27*poly (n+5) (up n 4 a) u v + 6*poly (n+5) (up n 2 a) u v -
        poly (n+5) (up n 0 a) u v := by
    unfold poly right mix
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [e,poly_up 4 1 rfl,poly_up 2 3 rfl,poly_up 0 5 rfl]
  ring

#print axioms TasakaFour.SliceForm.Cyclic.estimate
#print axioms TasakaFour.SliceForm.Cyclic.positive

end
end TasakaFour.SliceForm
