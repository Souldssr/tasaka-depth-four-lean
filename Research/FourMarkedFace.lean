import FourHeadExtend

/-!
# The two commutator levels at a maximum in any position

The following formulas also apply in every tie. Only the four-letter
bracket has to be symmetric in its final two entries.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {m : ℕ}

def face (f : Tensor) (m : ℕ) : Triple.Form := fun i j k => bracket f i j k m

def middleFace (f : Tensor) (m : ℕ) : Triple.Form := fun i j k => frontComm f m i j k

def outside (f : Tensor) (m : ℕ) : Triple.Form := fun i j k => bracket f m i j k

theorem face_of_outside (w : PairZero f) (m i j k : ℕ) :
    face f m i j k = outside f m j i k - outside f m i j k := by
  rw [face,w]
  unfold outside
  linear_combination bracket_rotate f m i j k - bracket_swap f j m i k

theorem face_zero_iff (w : PairZero f) (m : ℕ) :
    (∀ i j k, face f m i j k = 0) ↔
    (∀ i j k, outside f m i j k = outside f m j i k) := by
  simp only [face_of_outside w,sub_eq_zero]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm

section
variable (e : Equation n f) (b : Box n m f)
include e b

theorem middle_sum (w : PairZero f) (x y a : ℕ) :
    middleFace f m x y a = -lowerSum (level (face f m) y) a x := by
  have v := bracket_move e b m x y a
  have h : jump a m (fun i j => doubleCut f i j x y) = 0 := by
    apply jump_vanish
    intro i j ij
    apply sub_eq_zero.mp
    rw [doubleCut_diff]
    by_contra t
    have := bracket_bound b i j x y t
    omega
  have z : jump a y (fun i j => bracket f m x i j) = 0 :=
    jump_vanish fun i j _ => w _ _ _ _
  have g : (fun i j => bracket f m i j y - bracket f m j i y) =
      fun i j => -level (face f m) y i j := by
    funext i j
    rw [level,face_of_outside w]
    unfold outside
    ring
  rw [h,z,add_zero,add_zero,neg_jump,g] at v
  simp only [lowerSum,mul_neg,sum_neg_distrib,neg_neg] at v
  exact eq_neg_of_add_eq_zero_left v

theorem head_sum (x a d : ℕ) :
    two (diffL f m x) a d =
      lowerSum (fun i j => middleFace f m i j d - middleFace f m j i d) a x := by
  have v := outerL e b a m x d
  have z : jump a m (fun i j => Triple.cut (triL f d) i j x) = 0 := by
    apply jump_vanish
    intro i j ij
    have z (r s t : ℕ) (h : m < r ∨ m < s ∨ m < t) : f r s t d = 0 := by
      by_contra ne
      have := b _ _ _ _ ne
      omega
    rw [Triple.cut,Triple.cut,triL,triL,triL,triL,z _ _ _ (by omega),z _ _ _ (by omega),
      z _ _ _ (by omega),z _ _ _ (by omega)]
  rw [z,add_zero,sub_eq_zero,neg_jump] at v
  rw [v,lowerSum,lowerSum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  unfold Triple.cut triL middleFace frontComm
  ring

end

def headBinary (f : Tensor) (m : ℕ) : Prop := ∀ x a b, two (diffL f m x) a b = 0

theorem binary_iff_middle (e : Equation n f) (b : Box n m f) :
    headBinary f m ↔ ∀ i j d, middleFace f m i j d = middleFace f m j i d := by
  constructor
  · intro h i j d
    apply jump_detect (fun x y => middleFace f m x y d) (i+j) _ i j rfl
    intro a x _
    rw [neg_jump,← head_sum e b,h x,neg_zero]
  intro h x a d
  rw [head_sum e b]
  apply sum_eq_zero
  intro i _
  dsimp only
  rw [h i,sub_self,mul_zero]

theorem binary_iff_tri (e : Equation n f) (b : Box n m f) (w : PairZero f) :
    headBinary f m ↔ TriJac (n-m) (face f m) := by
  rw [binary_iff_middle e b]
  constructor
  · intro h
    refine ⟨?_,(bracket_jac f m).swap,(bracket_jac f m).cycle,?_⟩
    · intro i j k ne
      have := (bracket_bound b i j k m ne).1
      omega
    intro a x y _
    have u := h x y a
    rw [middle_sum e b w,middle_sum e b w,neg_inj] at u
    simpa only [lowerSum,level,mul_sub,sum_sub_distrib,sub_eq_zero] using
      (show lowerSum (level (face f m) y) a x = lowerSum (level (face f m) x) a y from u)
  intro p i j d
  rw [middle_sum e b w,middle_sum e b w,p.move]

#print axioms TasakaFour.Column.Curvature.face_zero_iff
#print axioms TasakaFour.Column.Curvature.middle_sum
#print axioms TasakaFour.Column.Curvature.head_sum
#print axioms TasakaFour.Column.Curvature.binary_iff_tri

end
end TasakaFour.Column.Curvature
