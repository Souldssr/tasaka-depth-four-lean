import FourEvenIntertwine
import FourEvenFactor

/-! # Removing the recovered boundary and reading the final zero face -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

def trimFour (f : Form) : Form := fun x y z w =>
  trim (fun a b c => f a b c w) x y z - trim (fun a b c => f a b c 0) x y z

theorem trim_three (f : Tri) (x y z : ℂ) :
    trim (extendThree f) x y z = trim f x y z := by
  unfold trim extendThree extendTwo
  abel

set_option maxHeartbeats 2000000 in
theorem trim_extend (f : Form) (x y z w : ℂ) :
    trimFour (extendFour f) x y z w = trimFour f x y z w := by
  unfold trimFour
  rw [← trim_three (fun a b c => f a b c w),← trim_three (fun a b c => f a b c 0)]
  unfold trim extendFour
  ring

theorem trim_form (r : Rows n) (x y z w : ℂ) :
    trimFour (form r) x y z w = form r x y z w := by
  simp [trimFour,trim,form,powE_zero]

theorem extend_inj (r : Rows n) : extendFour (form r) = 0 ↔ r=0 := by
  constructor
  · intro h
    apply form_zero
    intro x y z w
    rw [← trim_form,← trim_extend,h]
    simp [trimFour,trim]
  rintro rfl
  funext x y z w
  simp [extendFour,extendThree,extendTwo,form]

set_option maxHeartbeats 1500000 in
theorem last_zero (r : Rows n) (x y z : ℂ) :
    trim (fun a b c => extendFour (form r) a b c 0) x y z =
    form r x x y z + form r x y y z + form r x y z z := by
  have a (x y z : ℂ) : form r 0 x y z = 0 := by simp [form,powE_zero]
  have b (x y z : ℂ) : form r x 0 y z = 0 := by simp [form,powE_zero]
  have c (x y z : ℂ) : form r x y 0 z = 0 := by simp [form,powE_zero]
  have d (x y z : ℂ) : form r x y z 0 = 0 := by simp [form,powE_zero]
  simp only [trim,extendFour,extendThree,extendTwo,a,b,c,d]
  abel

#print axioms TasakaFour.EvenRows.extend_inj
#print axioms TasakaFour.EvenRows.last_zero
end
end TasakaFour.EvenRows
