import FourSquareAxis

/-! # Division by linear forms in three variables -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

open Polynomial in
theorem cancel_h {T : Q3} (u : H d U) (s : H n S) (t : H n T)
    {a b c : ℚ} (e : U a b c ≠ 0) (m : ∀ x y z, U x y z * S x y z = U x y z * T x y z)
    (x y z : ℚ) : S x y z = T x y z := by
  obtain ⟨p,hp⟩ := u.line a b c (x-a) (y-b) (z-c)
  obtain ⟨q,hq⟩ := s.line a b c (x-a) (y-b) (z-c)
  obtain ⟨r,hr⟩ := t.line a b c (x-a) (y-b) (z-c)
  have pq : p*q=p*r := by
    apply Polynomial.funext
    intro w
    rw [eval_mul,eval_mul,hp,hq,hr,m]
  have nz : p ≠ 0 := by
    intro h
    have f := hp 0
    rw [h,eval_zero] at f
    exact e (by simpa using f.symm)
  rw [mul_left_cancel₀ nz pq] at hq
  simpa only [one_mul,add_sub_cancel] using (hq 1).symm.trans (hr 1)

theorem split_h (u : H d U) :
    ∃ V, H (d-1) V ∧ ∀ x y z, U x y z = U 0 y z + x * V x y z := by
  induction u with
  | zero => exact ⟨_,H.zero,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨f,m,v⟩ := ih
    obtain ⟨g,n,w⟩ := jh
    refine ⟨_,m.add n,?_⟩
    intro x y z
    dsimp only
    rw [v x y z,w x y z]
    ring
  | atom i j k t e =>
    cases i with
    | zero => exact ⟨_,H.zero,by simp⟩
    | succ i =>
      refine ⟨_,H.atom i j k t (by omega),?_⟩
      intro x y z
      dsimp only
      rw [pow_succ,zero_pow (by omega : i+1≠0)]
      ring

theorem split_line (u : H d U) (e : ∀ y z, U y y z = 0) :
    ∃ V, H (d-1) V ∧ ∀ x y z, U x y z = (x-y) * V x y z := by
  obtain ⟨V,w,v⟩ := split_h (u.comp (H.xx.add H.yy) H.yy H.zz)
  refine ⟨_,w.comp (H.xx.sub H.yy) H.yy H.zz,?_⟩
  intro x y z
  simpa only [sub_add_cancel,zero_add,e] using v (x-y) y z

theorem split_square (u : H d U) (e : ∀ y z, U y y z = 0)
    (k : ∀ x y z, U x y z = U y x z) :
    ∃ V, H (d-2) V ∧ ∀ x y z, U x y z = (x-y)^2 * V x y z := by
  obtain ⟨V,w,v⟩ := split_line u e
  have g : ∀ x y z, V x y z = -V y x z := by
    refine cancel_h (H.xx.sub H.yy) w (w.comp H.yy H.xx H.zz).neg
      (a:=1) (b:=0) (c:=0) (by norm_num) ?_
    intro x y z
    rw [← v,k x y z,v y x z]
    ring
  have l (y z : ℚ) : V y y z = 0 := neg_eq_self.mp (g y y z).symm
  obtain ⟨W,h,p⟩ := split_line w l
  refine ⟨W,h,?_⟩
  intro x y z
  rw [v,p]
  ring

#print axioms TasakaFour.Column.Square.split_square
end
end TasakaFour.Column.Square
