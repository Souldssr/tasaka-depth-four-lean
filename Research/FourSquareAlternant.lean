import FourSquareVand

/-! # Factoring the square of the alternating product -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

structure Sign (k : ℚ) (U : Q3) : Prop where
  first : ∀ x y z, U (-x) y z = U x y z
  second : ∀ x y z, U x (-y) z = U x y z
  swap : ∀ x y z, U x y z = k * U y x z
  last : ∀ x y z, U x y z = k * U x z y

theorem sign_of_total (u : Total U) : Sign 1 U :=
  ⟨u.fst,u.snd,fun x y z => by rw [one_mul,u.exch],fun x y z => by rw [one_mul,u.last]⟩

theorem sign_total (u : Sign 1 U) : Total U := by
  have h (x y z : ℚ) : U x y z = U x z y := by simpa only [one_mul] using u.last x y z
  exact ⟨⟨u.first,u.second,fun x y z => by rw [h,u.second,h x z y],
    fun x y z => by simpa only [one_mul] using u.swap x y z⟩,h⟩

variable {c : ℚ}

theorem sign_quotient (u : Sign c U) (s : H d S)
    (e : ∀ x y z, U x y z = vand x y z*S x y z) : Sign (-c) S := by
  have t : vand 0 1 2 ≠ 0 := by norm_num [vand]
  constructor
  · refine cancel_h vand_h (s.comp H.xx.neg H.yy H.zz) s t ?_
    intro x y z
    simpa only [e,vand,neg_sq] using u.first x y z
  · refine cancel_h vand_h (s.comp H.xx H.yy.neg H.zz) s t ?_
    intro x y z
    simpa only [e,vand,neg_sq] using u.second x y z
  · refine cancel_h vand_h s ((s.comp H.yy H.xx H.zz).scale (-c)) t ?_
    intro x y z
    have q := u.swap x y z
    rw [e,e] at q
    unfold vand at q ⊢
    linear_combination q
  refine cancel_h vand_h s ((s.comp H.xx H.zz H.yy).scale (-c)) t ?_
  intro x y z
  have q := u.last x y z
  rw [e,e] at q
  unfold vand at q ⊢
  linear_combination q

theorem sign_factor (u : Sign c U) (v : H d U)
    (e : ∀ x y, U x x y=0) (g : ∀ x y, U y x x=0) :
    ∃ V, H (d-6) V ∧ Sign (-c) V ∧ ∀ x y z, U x y z = vand x y z * V x y z := by
  obtain ⟨V,h,s⟩ := split_vand v e (fun x y => by rw [u.first,e]) g
    (fun x y => by rw [u.second,g]) (fun x y => by rw [u.last,e,mul_zero])
    (fun x y => by rw [u.last,u.second,e,mul_zero])
  exact ⟨V,h,sign_quotient u h s,s⟩

theorem square_factor (u : Total U) (v : H d U) (e : ∀ x y, U x y y=0) :
    ∃ V, H (d-12) V ∧ Total V ∧ ∀ x y z, U x y z = (vand x y z)^2 * V x y z := by
  obtain ⟨W,h,w,m⟩ := sign_factor (sign_of_total u) v
    (fun x y => by rw [u.last,u.exch x y,e]) (fun x y => e y x)
  have l (x y : ℚ) : W x x y=0 := by linarith [w.swap x x y]
  have k (x y : ℚ) : W y x x=0 := by linarith [w.last y x x]
  obtain ⟨V,g,r,f⟩ := sign_factor w h l k
  rw [neg_neg] at r
  refine ⟨V,g,sign_total r,?_⟩
  intro x y z
  rw [m,f]
  ring

#print axioms TasakaFour.Column.Square.square_factor
end
end TasakaFour.Column.Square
