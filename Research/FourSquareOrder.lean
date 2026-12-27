import FourSquareBranch

/-! # Order along the last coordinate plane -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

def OrderAt (k : ℕ) (U : Q3) : Prop :=
  ∃ n T, H n T ∧ ∀ x y z, U x y z = z^k*T x y z

open Polynomial in
theorem cancel_pow {T : Q3} {m : ℕ} (w : H d U) (t : H m T) (k : ℕ)
    (e : ∀ x y z, z^k * U x y z = z^k * T x y z) (x y z : ℚ) :
    U x y z = T x y z := by
  obtain ⟨p,h⟩ := w.line x y 0 0 0 1
  obtain ⟨q,g⟩ := t.line x y 0 0 0 1
  simp only [mul_zero,add_zero,mul_one,zero_add] at h g
  have a : Polynomial.X^k*p=Polynomial.X^k*q := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,eval_pow,eval_X,h,g,e]
  have b := mul_left_cancel₀ (pow_ne_zero k (Polynomial.X_ne_zero (R:=ℚ))) a
  rw [← h,← g,b]

theorem strip_power (w : H d U) (e : OrderAt (k+l) (fun x y z => z^k * U x y z)) :
    OrderAt l U := by
  obtain ⟨m,V,v,h⟩ := e
  exact ⟨m,V,v,cancel_pow w ((H.zz.pow l).mul v) k
    (fun x y z => by simpa only [pow_add,mul_assoc] using h x y z)⟩

theorem strip_factor (w : H d U) (g : H n S)
    (v : S 1 1 0 ≠ 0) (e : OrderAt (k+1) (fun x y z => S x y z * U x y z)) :
    ∃ T, H (d-1) T ∧ (∀ x y z, U x y z = z*T x y z) ∧
      OrderAt k (fun x y z => S x y z * T x y z) := by
  obtain ⟨m,V,h,r⟩ := e
  have c (x y : ℚ) : U x y 0=0 :=
    cancel_z (g.comp H.xx H.yy H.zero) (w.comp H.xx H.yy H.zero)
      (a:=1) (b:=1) (c:=0) v (fun x y _ => by simpa using r x y 0) x y 0
  obtain ⟨A,a,l⟩ := split_h (w.comp H.yy H.zz H.xx)
  let T : Q3 := fun x y z => A z x y
  have t : H (d-1) T := a.comp H.zz H.xx H.yy
  have f (x y z : ℚ) : U x y z = z * T x y z := by simpa only [c,zero_add] using l z x y
  refine ⟨T,t,f,?_⟩
  apply strip_power (k:=1) (g.mul t)
  refine ⟨m,V,h,?_⟩
  intro x y z
  rw [add_comm 1 k,← r]
  dsimp only
  rw [f,pow_one]
  ring

theorem strip_double (w : H d U) (g : H n S) (v : S 1 1 0 ≠ 0)
    (e : OrderAt 2 (fun x y z => S x y z * U x y z)) (x y : ℚ) :
    U x y 0 = 0 ∧ Slope (U x y) 0 := by
  obtain ⟨T,t,f,r⟩ := strip_factor w g v e
  obtain ⟨V,h,l,_⟩ := strip_factor t g v r
  obtain ⟨p,a⟩ := h.line x y 0 0 0 1
  simp only [mul_zero,add_zero,mul_one,zero_add] at a
  refine ⟨by rw [f,zero_mul], Polynomial.X^2*p,?_,by simp [Polynomial.derivative_mul]⟩
  intro z
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,a,f,l]
  ring

#print axioms TasakaFour.Column.Square.strip_double
end
end TasakaFour.Column.Square
