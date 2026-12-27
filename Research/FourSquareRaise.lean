import FourSquareOrder

/-! # Each pair of missing boundary orders gives a squared alternating factor -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

def weight4 (x y t : ℚ) := -64*x*y*(x+y)*(x+y+t)

theorem weight4_h : H 4 weight4 :=
  ((((H.xx.scale (-64)).mul H.yy).mul (H.xx.add H.yy)).mul ((H.xx.add H.yy).add H.zz))

theorem weight4_pow (k : ℕ) : H (4*k) (fun x y t => weight4 x y t ^ k) := by
  induction k with
  | zero => simp only [Nat.mul_zero,pow_zero]; exact H.cn _
  | succ k ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul weight4_h

theorem OrderAt.less {m : ℕ} (e : OrderAt m U) (k : ℕ) (h : k≤m) : OrderAt k U := by
  obtain ⟨d,T,t,v⟩ := e
  refine ⟨_,_,(H.zz.pow (m-k)).mul t,?_⟩
  intro x y z
  rw [v,← mul_assoc,← pow_add,show k+(m-k)=m by omega]

theorem vand_value (x y t : ℚ) :
    vand (2*x+y+t) (y+t) (y-t) = t * weight4 x y t * (x+t) := by
  unfold vand weight4
  ring

theorem cut_value (u : Total U) (p : PlaneForm R U)
    (e : ∀ x y z, U x y z = vand x y z ^ k * S x y z) (x y t : ℚ) :
    R x y (-(x+y+t)) t =
      t^k * (weight4 x y t ^ k * (branch S k x y t - branch S k y x t)) := by
  rw [p x (-(x+y+t)) y t (by ring),show x+ -(x+y+t) = -(y+t) by ring,
    show x- -(x+y+t) = 2*x+y+t by ring,show y- -(x+y+t)=2*y+x+t by ring,
    u.fst,u.exch (y+t),u.last (x+t),u.exch (x+t),e,e,vand_value,vand_value,
    show weight4 y x t = weight4 x y t by unfold weight4; ring,branch,branch]
  simp only [mul_pow]
  ring

theorem plane_order (u : Total U) (v : H d U) (z : ∀ x, U x x x=0) (p : PlaneForm R U)
    (m : ℕ) (h : OrderAt (2*m) (fun x y t => R x y (-(x+y+t)) t)) :
    ∃ S, H (d-12*m) S ∧ Total S ∧
      ∀ x y t, U x y t = vand x y t ^ (2*m) * S x y t := by
  induction m with
  | zero => exact ⟨U,by simpa using v,u,fun _ _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨V,w,r,e⟩ := ih (h.less _ (by omega))
    have a := weight4_pow (2*m)
    have b := branch_h w (2*m)
    have c := b.sub (b.comp H.yy H.xx H.zz)
    have g := strip_power (k:=2*m) (l:=2) (a.mul c)
      (by simpa only [Nat.mul_succ,cut_value u p e] using h)
    have n := strip_double c a (by
      exact pow_ne_zero _ (show weight4 1 1 0 ≠ 0 by norm_num [weight4])) g
    have y : ∀ x y, V x y y=0 := by
      apply branch_test w r (2*m) (fun x y => sub_eq_zero.mp (n x y).1) (fun x y => (n x y).2)
      intro hm x
      have f := e x x x
      rw [hm,pow_zero,one_mul] at f
      exact f.symm.trans (z x)
    obtain ⟨T,q,t,l⟩ := square_factor r w y
    refine ⟨T,?_,t,?_⟩
    · rw [show d-12*(m+1)=d-12*m-12 by omega]
      exact q
    intro x y z
    rw [e,l,Nat.mul_succ,pow_add,mul_assoc]

#print axioms TasakaFour.Column.Square.plane_order
end
end TasakaFour.Column.Square
