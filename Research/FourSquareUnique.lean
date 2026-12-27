import FourSquareFixed

/-! # The symmetric polynomial can be recovered uniquely -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

theorem corner_read (u : Total U) (p : PlaneForm R U) (x y z : ℚ) :
    BrownThree.corner (vertex U) x y z = R (-x) (x-y) (y-z) z := by
  rw [p _ (y-z) (x-y) _ (by ring),BrownThree.corner,vertex,vertex]
  rw [show -x+(y-z)= -(x-y+z) by ring,show -x-(y-z)= -(x+y-z) by ring,
    show x-y-z= -(-x+y+z) by ring,show -x+z=y-x-y+z by ring,
    show -x-z= -(-(y-x)+y+z) by ring,show x-y-(y-z)= -(y-x+y-z) by ring]
  simp only [u.fst,u.snd,u.trd]
  rw [u.exch (x-y+z) (x+y-z),u.last (x+y-z) (x-y+z)]
  rw [u.exch (y-x-y+z),u.last (-(y-x)+y+z) (y-x-y+z),u.exch (-(y-x)+y+z)]

theorem total_period (v : H d U) (w : ∀ x y z, U x y z = U x z y)
    (e : ∀ x y z, U x y z = U (y-x) y z) (x y z : ℚ) : U x y z = U 0 y z := by
  have f (a b c : ℚ) : U a b c = U (c-a) b c := by
    rw [w,e,w (c-a)]
  have g (a b c : ℚ) : U (a+b) (b+c) c = U a (b+c) c := by
    rw [e,show b+c-(a+b)=c-a by ring,← f]
  simpa only [sub_add_cancel] using (v.comp H.xx (H.yy.add H.zz) H.zz).period g x (y-z) z

theorem vertex_zero (v : H d U) (t : 0<d)
    (w : ∀ x y z, U x y z = U x z y) (u : ∀ x y z, U x y z = U y x z)
    (e : ∀ x y z, U x y z = U (y-x) y z) : U = 0 := by
  have m := total_period v w e
  have q := v.homog 0 0 0 0
  simp only [zero_mul,zero_pow t.ne'] at q
  funext x y z
  rw [m,u,m y,w 0 0,u,m z,q]
  rfl

theorem plane_unique (v : H d U) (v' : H d S) (t : 0<d)
    (u : Total U) (u' : Total S) (p : PlaneForm R U) (q : PlaneForm R S) : U = S := by
  have l (T : Q3) (g : Total T) (x y z : ℚ) : vertex T x y z = vertex T x z y := by
    rw [vertex,vertex,show x+z-y=x-y+z by ring,show -x+z+y= -x+y+z by ring,
      show x-z+y=x+y-z by ring,g.exch,g.last,g.exch (-x+y+z)]
  have m (T : Q3) (g : Total T) (x y z : ℚ) : vertex T x y z = vertex T y x z := by
    rw [vertex,vertex,add_comm x y,show -y+x+z=x-y+z by ring,show y-x+z= -x+y+z by ring,g.last]
  have h := vertex_zero (v.vertex.sub v'.vertex) t
    (fun x y z => by rw [l _ u x y z,l _ u' x y z])
    (fun x y z => by rw [m _ u x y z,m _ u' x y z])
    (fun x y z => by
      have a := corner_read u p x y z
      have b := corner_read u' q x y z
      unfold BrownThree.corner at a b
      linear_combination a - b)
  have g : vertex U = vertex S := by
    funext x y z
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun h x) y) z)
  funext x y z
  have z' := congrFun (congrFun (congrFun g ((x+z)/2)) ((x+y)/2)) ((y+z)/2)
  rw [vertex,vertex] at z'
  convert z' using 1 <;> congr 1 <;> ring

#print axioms TasakaFour.Column.Square.plane_unique
end
end TasakaFour.Column.Square
