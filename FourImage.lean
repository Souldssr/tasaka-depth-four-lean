import FourSlots

/-!
# The image lies in the left kernel

Two applications of the depth-three identity, with different free slots,
account for all terms except the disjoint insertions. Those cancel by
skew symmetry and commutation. No assumption about the rank in depth four
is used.
-/
namespace TasakaFour
noncomputable section
open Slots BrownThree BrownThree.Tasaka Finset
variable {n : ℕ}

theorem Front.rot_middle {p : Rows n} (h : Front p) : Middle (rot n p) := by
  have e (t x y z : ℂ) : form (rot n p) t x y z = form p x y z t := by
    unfold form
    rw [← (push4 n).sum_comp (fun u => (p u : ℂ) *
      (powE u.a x * (powE u.b y * (powE u.c z * powE u.d t))))]
    apply sum_congr rfl
    intro u _
    change (p (push4 n u) : ℂ) * _ = _
    simp only [push4,Equiv.coe_fn_mk]
    ring
  intro t x y z
  rw [e,e,e]
  exact h x y z t

theorem Front.other_middle {p : Rows n} (h : Front p) :
    Middle (A n (B n p)) := by
  have e (t x y z : ℂ) : form (A n (B n p)) t x y z = form p x y t z := by
    unfold form
    rw [← (push3 n).sum_comp (fun u => (p u : ℂ) *
      (powE u.a x * (powE u.b y * (powE u.c t * powE u.d z))))]
    apply sum_congr rfl
    intro u _
    change (p (push3 n u) : ℂ) * _ = _
    simp only [push3,Equiv.coe_fn_mk]
    ring
  intro t x y z
  rw [e,e,e]
  exact h x y t z

theorem Middle.period {p : Rows n} (h : Middle p) (i : Head n) :
    sectionAt p i ∈ pv (n-i.val) := by
  apply (period_iff _).mp
  intro x y z
  apply sub_eq_zero.mp
  apply powers_ext (n:=n) (fun j => encode _ (sectionAt p j) x y z -
    (encode _ (sectionAt p j) (y-x) y z - encode _ (sectionAt p j) (y-x) x z)) _ i
  intro t
  simp only [mul_sub,sum_sub_distrib,← form_slice]
  exact sub_eq_zero.mpr (h t x y z)

theorem Middle.XY {p : Rows n} (h : Middle p) :
    (Y n).vecMulLinear ((X n).vecMulLinear p) = 0 := by
  apply section_ext
  intro i
  rw [Y_slice,X_slice]
  exact (xi _ ⟨_, h.period i⟩).property

theorem Middle.sign {p : Rows n} (h : Middle p) :
    (Y n).vecMulLinear p = -F n p := by
  have g : (Y n).vecMulLinear p - p = -(X n).vecMulLinear p := by
    apply section_ext
    intro i
    have e := sign_on_pv (h.period i)
    simp only [Matrix.vecMulLinear_apply,Matrix.vecMul_sub,Matrix.vecMul_one] at e
    change sectionAt ((Y n).vecMulLinear p) i - sectionAt p i =
      -sectionAt ((X n).vecMulLinear p) i
    rw [X_slice,Y_slice]
    exact e
  rw [X_eq] at g
  exact sub_eq_iff_eq_add.mp g |>.trans (by abel)

theorem Middle.cancel {p : Rows n} (h : Middle p) :
    D n (F n p) + F n (B n (F n p)) = 0 := by
  have e := h.XY
  rw [X_eq,map_add,h.sign,Y_eq] at e
  exact Eq.trans (b:=-F n p + (F n p + D n (F n p) + F n (B n (F n p)))) (by abel) e

theorem Front.top {p : Rows n} (h : Front p) : T n (p + D n p) = 0 := by
  have e := h.rot_middle.XY
  rw [X_eq,← rot_D,← map_add,← rot_T] at e
  funext u
  exact congrFun e ((push4 n).symm u)

theorem Front.YZ {p : Rows n} (h : Front p) :
    (Z n).vecMulLinear ((Y n).vecMulLinear p) = 0 := by
  have a : A n p = -p := h.skew
  have e := h.other_middle.cancel
  rw [Y_eq,map_add,Z_eq,h.top,zero_add,map_add,map_add,BA_D,a,map_neg,map_neg,
    map_add,map_neg,map_neg,Z_eq,T_eq,A_F,H_F]
  exact Eq.trans (b:=D n (F n (A n (B n p))) + F n (B n (F n (A n (B n p))))) (by abel) e

theorem Front.image {p : Rows n} (h : Front p) :
    (Z n).vecMulLinear ((Z n - 1).vecMulLinear p) = 0 := by
  rw [sign_on_front h,map_neg,h.YZ,neg_zero]

#print axioms TasakaFour.Front.image
end
end TasakaFour
