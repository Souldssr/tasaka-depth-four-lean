import FourSquareTangent

/-! # A repeated-root criterion for each successive quotient -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

theorem branch_test (v : H d U) (u : Total U) (k : ℕ)
    (e : ∀ x y, branch U k x y 0 = branch U k y x 0)
    (w : ∀ x y, Slope (fun t => branch U k x y t - branch U k y x t) 0)
    (z : k=0 → ∀ x, U x x x=0) (x y : ℚ) : U x y y = 0 := by
  have r (p q : ℚ) : center U k p q = center U k q p := by
    rw [center,center,mul_comm p q,e]
  have l (p q : ℚ) : ∃ a, Slope (fun t => center U k (p+t) q) a ∧
      Slope (fun t => center U k p (q+t)) a := by
    obtain ⟨a,s,h⟩ := branch_slope u v k p q
    obtain ⟨b,t,n⟩ := branch_slope u v k q p
    have eq := sub_eq_zero.mp ((s.sub t).unique (w p q))
    rw [mul_comm q p,← eq] at n
    exact ⟨_,h,by simpa only [r p] using n⟩
  have m (y : ℚ) : center U k 0 y = 0 := by
    by_cases t : k=0
    · simp [center,branch,t,z t]
    simp [center,t]
  have h : H ((k+k)+k) (fun p q (_ : ℚ) => (p*q)^k*p^k) := by
    simp only [mul_pow]
    exact ((H.xx.pow k).mul (H.yy.pow k)).mul (H.xx.pow k)
  have t : H 1 (fun p q (_ : ℚ) => 2*p+q) := (H.xx.scale 2).add H.yy
  have g (p q : ℚ) : (p*q)^k*p^k * U (2*p+q) q q=0 := by
    simpa only [center,branch,add_zero,sub_zero,← mul_assoc] using
      tangent_const _ (center_h v k) l m p q
  have a := cancel_z h (v.comp t H.yy H.yy) (a:=1) (b:=1) (c:=0) (by simp)
    (fun p q _ => g p q) ((x-y)/2) y 0
  rwa [show 2*((x-y)/2)+y=x by ring] at a


theorem branch_h (v : H d U) (k : ℕ) : H (k+d) (branch U k) := by
  have e : H 1 (fun x y z => 2*x+y+z) := ((H.xx.scale 2).add H.yy).add H.zz
  exact ((H.xx.add H.zz).pow k).mul (v.comp e (H.yy.add H.zz) (H.yy.sub H.zz))

#print axioms TasakaFour.Column.Square.branch_test
end
end TasakaFour.Column.Square
