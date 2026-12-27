import BrownTranslate

/- A fixed tensor in V ⊗ P is cyclic and alternating. Record the symmetries
   and the period relation both as functions and as rational polynomials. -/
namespace BrownThree
noncomputable section
open MvPolynomial
variable {n : ℕ} {p : vp n}

theorem fixed_cyclic (h : bracket n p = 0) (x y z : ℂ) :
    encode n p.val x y z = encode n p.val z x y := by
  rw [bracket_apply,sub_eq_zero] at h
  exact (congrArg (fun r => encode n r x y z) h).trans (encode_move p.val x y z)

theorem fixed_swap (h : bracket n p = 0) (x y z : ℂ) :
    encode n p.val y x z = -encode n p.val x y z := by
  rw [fixed_cyclic h y x z,fixed_cyclic h x y z]
  exact eq_neg_of_add_eq_zero_left (skew_of_vp p.property z y x)

theorem fixed_norm (h : bracket n p = 0) (x y z : ℂ) :
    encode n p.val x y z + encode n p.val (-y) (x-y) z +
      encode n p.val (y-x) (-x) z = 0 := by
  rw [fixed_cyclic h x y z,fixed_cyclic h (-y) (x-y) z,fixed_cyclic h (y-x) (-x) z]
  have t := ((mem_vp_iff p.val).mp p.property).2 z x y
  rw [add_right_comm]
  simpa only [encode,combine_eval,mon,powE_neg] using t

theorem form_cyclic (h : bracket n p = 0) :
    bind₁ ![X 1,X 2,X 0] (asForm p.val) = asForm p.val := by
  apply form_ext
  intro x
  rw [asForm_bind,asForm_eval]
  simpa using fixed_cyclic h (x 1) (x 2) (x 0)

theorem form_swap (h : bracket n p = 0) :
    bind₁ ![X 1,X 0,X 2] (asForm p.val) = -asForm p.val := by
  apply form_ext
  intro x
  rw [asForm_bind,map_neg,Rat.cast_neg,asForm_eval]
  simpa using fixed_swap h (x 0) (x 1) (x 2)

theorem form_norm (h : bracket n p = 0) :
    asForm p.val + bind₁ ![-X 1,X 0-X 1,X 2] (asForm p.val) +
      bind₁ ![X 1-X 0,-X 0,X 2] (asForm p.val) = 0 := by
  apply form_ext
  intro x
  rw [map_add,map_add,map_zero,Rat.cast_add,Rat.cast_add,Rat.cast_zero,
    asForm_eval,asForm_bind,asForm_bind]
  simpa using fixed_norm h (x 0) (x 1) (x 2)

end
end BrownThree
