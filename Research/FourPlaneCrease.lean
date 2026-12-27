import FourAffineSlope

/-! # The plane imposes a double zero at the corner -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

def Blank (n : ℕ) (F : Tensor) : Prop :=
  ∀ t a b c d, a+b+c+d=0 → joint n F t a b c d = 0

theorem joint_plane (h : System n F) (t c d : ℚ) :
    H (2*(n+4)) (fun x y z => joint n F (t*z) x y (c*z) (d*z)) := by
  simp only [together_eval h]
  refine H.sum _ (fun r x y z =>
    four (n+4-r) (together (positive F) r) x y (c*z) (d*z) * mono r (t*z)) ?_
  intro r hr
  have := mem_range.mp hr
  have w := four_h (n+4-r) (together (positive F) r) H.xx H.yy (H.zz.scale c) (H.zz.scale d)
  convert w.mul (mono_h (H.zz.scale t) r) using 1
  omega

theorem joint_neg (h : System n F) (t a b c d : ℚ) :
    joint n F t (-a) b c d = joint n F t a b c d := by
  rw [together_eval h,together_eval h]
  simp only [four,mono_neg]

namespace Blank
variable (h : System n F) (z : Blank n F)
include h z

theorem plane (a b c d : ℚ) (v : a+b+c+d=0) : base n F a b c d = 0 :=
  (joint_corner h).mp (fun t s c d e => z t 0 s c d (by linarith)) _ _ _ _ v

theorem corner (t s c d : ℚ) (v : s+c+d=0) :
    Slope (fun u => joint n F t 0 (s+u) c d) 0 := by
  have r := crease (s:=s) (joint_plane h t c d)
    (fun x => z _ _ _ _ _ (by simp; linarith))
    (fun x => (joint_neg h (t*1) x (s+x) (c*1) (d*1)).symm.trans (z _ _ _ _ _ (by simp; linarith)))
  simpa only [mul_one] using r

theorem transverse (x s c d : ℚ) (v : s+c+d=0) (hs : s≠0) :
    Slope (fun t => base n F x (x+(s+t)) c d) 0 := by
  let U : Q3 := fun x y z => base n F x (x+y) (c*z) (d*z)
  have hu : H (2*(n+4)) U :=
    four_h _ _ H.xx (H.xx.add H.yy) (H.zz.scale c) (H.zz.scale d)
  have a (u : ℚ) : U u s 1 = 0 := by
    simp only [U,mul_one]
    change endPair n F c d u (u+s) = 0
    rw [← (edge_end h c d).neg]
    exact z.plane h _ _ _ _ (by linarith)
  have b (y : ℚ) : U 0 y 1 = 0 := (edge_end h (c*1) (d*1)).axis _
  have m (u : ℚ) : Slope (fun t => U (u+s) (s+t) 1 - U (u-t) (s+t) 1) 0 := by
    have e : (fun t => U (u+s) (s+t) 1 - U (u-t) (s+t) 1) =
        (fun t => joint n F (u+s) 0 (s+t) c d * 2) := by
      funext t
      simp only [U,mul_one,joint_boundary h,show u+s-(s+t)=u-t by ring,
        show u-t+(s+t)=u+s by ring]
      ring
    rw [e]
    simpa only [zero_mul,mul_zero,add_zero] using (z.corner h (u+s) s c d v).mul (Slope.cn 2)
  simpa only [U,mul_one] using shift_slope hu hs a b m x

end Blank

#print axioms TasakaFour.Column.Pentagon.Blank.transverse
end
end TasakaFour.Column.Pentagon
