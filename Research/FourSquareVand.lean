import FourSquareDivision

/-! # Three differences of squares -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

def vand (x y z : ℚ) := (x^2-y^2)*(y^2-z^2)*(z^2-x^2)

theorem vand_h : H 6 vand :=
  (((H.xx.pow 2).sub (H.yy.pow 2)).mul ((H.yy.pow 2).sub (H.zz.pow 2))).mul
    ((H.zz.pow 2).sub (H.xx.pow 2))

theorem cancel_z (u : H d U) (s : H n S)
    {a b c : ℚ} (e : U a b c ≠ 0) (m : ∀ x y z, U x y z * S x y z = 0)
    (x y z : ℚ) : S x y z = 0 :=
  cancel_h u s H.zero e (by simpa using m) x y z

theorem split_pair (u : H d U) (e : ∀ y z, U y y z = 0) (f : ∀ y z, U (-y) y z = 0) :
    ∃ V, H (d-2) V ∧ ∀ x y z, U x y z = (x^2-y^2) * V x y z := by
  obtain ⟨V,w,v⟩ := split_line u e
  have h (x y : ℚ) : V (-x) x y = 0 := by
    refine cancel_z (H.xx.neg.sub H.xx) (w.comp H.xx.neg H.xx H.yy)
      (a:=1) (b:=0) (c:=0) (by norm_num) (fun a b _ => ?_) x y 0
    exact (v (-a) a b).symm.trans (f a b)
  obtain ⟨W,t,k⟩ := split_line (w.comp H.xx.neg H.yy H.zz) h
  refine ⟨_,(t.comp H.xx.neg H.yy H.zz).neg,?_⟩
  intro x y z
  have r := k (-x) y z
  rw [neg_neg] at r
  rw [v,r]
  ring

theorem peel (s : H n S) (e : ∀ x y z, U x y z = (x^2-y^2)*S x y z)
    {a b c : Q3} (w : H 1 a) (g : H 1 b) (k : H 1 c)
    {i j l : ℚ} (v : (a i j l)^2 ≠ (b i j l)^2)
    (r : ∀ x y z, U (a x y z) (b x y z) (c x y z) = 0) :
    ∀ x y z, S (a x y z) (b x y z) (c x y z) = 0 := by
  refine cancel_z ((w.pow 2).sub (g.pow 2)) (s.comp w g k)
    (a:=i) (b:=j) (c:=l) (sub_ne_zero.mpr v) ?_
  intro x y z
  exact (e _ _ _).symm.trans (r x y z)

theorem split_vand (u : H d U) (e : ∀ x y, U x x y=0)
    (f : ∀ x y, U (-x) x y=0) (g : ∀ x y, U y x x=0)
    (k : ∀ x y, U y (-x) x=0) (m : ∀ x y, U x y x=0)
    (l : ∀ x y, U x y (-x)=0) :
    ∃ V, H (d-6) V ∧ ∀ x y z, U x y z = vand x y z * V x y z := by
  obtain ⟨A,w,r⟩ := split_pair u e f
  have g' (x y : ℚ) : A y x x = 0 :=
    peel w r H.yy H.xx H.xx (i:=1) (j:=0) (l:=0) (by norm_num) (fun i j _ => g i j) x y 0
  have k' (x y : ℚ) : A y (-x) x = 0 :=
    peel w r H.yy H.xx.neg H.xx (i:=1) (j:=0) (l:=0) (by norm_num) (fun i j _ => k i j) x y 0
  obtain ⟨B,h,b⟩ := split_pair (w.comp H.zz H.xx H.yy) g' k'
  have m' (x y : ℚ) : A x y x = 0 :=
    peel w r H.xx H.yy H.xx (i:=1) (j:=0) (l:=0) (by norm_num) (fun i j _ => m i j) x y 0
  have l' (x y : ℚ) : A x y (-x) = 0 :=
    peel w r H.xx H.yy H.xx.neg (i:=1) (j:=0) (l:=0) (by norm_num) (fun i j _ => l i j) x y 0
  have c (x y : ℚ) : B y x x = 0 :=
    peel h b H.yy H.xx H.xx (i:=1) (j:=0) (l:=0) (by norm_num) (fun i j _ => m' i j) x y 0
  have a (x y : ℚ) : B y (-x) x = 0 :=
    peel h b H.yy H.xx.neg H.xx (i:=1) (j:=0) (l:=0) (by norm_num) (fun i j _ => l' i j) x y 0
  obtain ⟨V,v,p⟩ := split_pair (h.comp H.zz H.xx H.yy) c a
  refine ⟨_,v.comp H.zz H.xx H.yy,?_⟩
  intro x y z
  rw [r,b y z x,p z x y,vand]
  ring

#print axioms TasakaFour.Column.Square.split_vand
end
end TasakaFour.Column.Square
