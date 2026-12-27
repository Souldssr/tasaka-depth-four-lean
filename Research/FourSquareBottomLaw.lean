import FourSquareBottom

/-! # Simultaneous formulas for the common bottom face -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}
variable {h : ℕ}

def principal (U : Q3) (m : ℕ) (x y : ℚ) :=
  weight4 x y 0 ^ (2*m) * (branch U (2*m) x y 0 - branch U (2*m) y x 0)

theorem bottom_formula (s : System n F) (w : floorAt F h) (g : b ≤ h) (a : h ≤ n) :
    ∃ U V, H (2*(n+3-b)) U ∧ Total U ∧ PlaneForm (four (n+3-b) (tensor F b)) U ∧
      H (2*(n+3-b) - 12*(h-b)) V ∧ Total V ∧
      (∀ x y z, U x y z = vand x y z ^ (2*(h-b))*V x y z) ∧
      ∀ x y, tri (n+3-h) (bottom F h) x y (x+y) =
        (2*(h-b)).factorial * principal V (h-b) x y := by
  let d := n+3-b
  let m := h-b
  obtain ⟨U,u,r,p,_,z⟩ := symmetric_plane s d b (by unfold d; omega)
  obtain ⟨S,t,e,v⟩ := extract (tensor F b) (d:=d) (m:=m) (by unfold d m; omega)
    (low_tensor s w g)
  obtain ⟨V,q,l,k⟩ := plane_order r u (fun x => (z x).1) p m ⟨_,S,t,e⟩
  refine ⟨U,V,u,r,p,q,l,k,?_⟩
  have c := branch_h q (2*m)
  have i := (weight4_pow (2*m)).mul (c.sub (c.comp H.yy H.xx H.zz))
  have j := cancel_pow t i (2*m) (fun x y z => (e x y z).symm.trans (cut_value r p k x y z))
  have eq : (fun a b' c => tensor F b a b' c m) = bottom F h :=
    funext fun _ => funext fun _ => funext fun _ => low_lead s w g _ _ _
  intro x y
  have y' : S x y 0 = principal V m x y := j x y 0
  have f := v x y
  rw [eq,show d-m=n+3-h by unfold d m; omega,y'] at f
  rw [mul_comm]
  exact (div_eq_iff (by positivity : ((2*m).factorial : ℚ) ≠ 0)).mp f.symm

theorem excessive_order (v : H d U) (w : H (d-12*k) S)
    (e : ∀ x y z, U x y z = vand x y z ^ (2*k)*S x y z)
    (low : d < 12*k) : U = 0 := by
  have h (i : ℕ) : H (6*i) (fun x y z => vand x y z ^ i) := by
    induction i with
    | zero => simp only [Nat.mul_zero,pow_zero]; exact H.cn _
    | succ i ih =>
      simp only [Nat.mul_succ,pow_succ]
      exact ih.mul vand_h
  have u : H (6*(2*k)+(d-12*k)) U := by
    rw [show U = _ from funext fun x => funext fun y => funext fun z => e x y z]
    exact (h _).mul w
  funext x y z
  have p : (2:ℚ)^d ≠ 2^(6*(2*k)+(d-12*k)) :=
    (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) (by omega : d<6*(2*k)+(d-12*k))).ne
  have t := (v.homog 2 x y z).symm.trans (u.homog 2 x y z)
  exact (mul_eq_zero.mp (by rw [sub_mul,t,sub_self] :
    ((2:ℚ)^d - 2^(6*(2*k)+(d-12*k))) * U x y z = 0)).resolve_left (sub_ne_zero.mpr p)

#print axioms TasakaFour.Column.Square.bottom_formula
#print axioms TasakaFour.Column.Square.excessive_order
end
end TasakaFour.Column.Square
