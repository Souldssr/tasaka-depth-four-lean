import FourWordZero
import FourAvoid

/-! # The transposed Brown product on a tensor symmetric in the last three slots -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

theorem jump_change {g u : Slice} (a b : ℕ)
    (e : ∀ i j, i+j=a+b → g i j = u i j) : jump a b g = jump a b u :=
  jump_eq (fun i j h => by rw [e i j h,e j i (by omega)])

namespace Potential
variable (h : Potential (values q))
include h

theorem act_Z (a b c d : ℕ) (t : a+b+c+d=n) :
    values ((Z n).mulVecLin q) a b c d = actOne (values q) b a c d := by
  rw [move_Z _ _ _ _ _ t,actOne,two,h.right b c d a,h.left b c a d,
    jump_vanish (g:=fun i j => values q b i j d) (fun i j _ => h.left b i j d),
    jump_vanish (g:=fun i j => values q b c i j) (fun i j _ => h.right b c i j),
    add_zero,add_zero]

theorem act_Y (a b c d : ℕ) (t : a+b+c+d=n) :
    values ((Y n).mulVecLin ((Z n).mulVecLin q)) a b c d = actTwo (values q) c a b d := by
  rw [move_Y _ _ _ _ _ t,h.act_Z _ _ _ _ (by omega),actTwo,two,h.one_right c a d b,
    jump_change (g:=fun i j => values ((Z n).mulVecLin q) a i j d)
      (u:=fun i j => actOne (values q) i a j d) b c (fun i j _ => h.act_Z _ _ _ _ (by omega)),
    jump_change (g:=fun i j => values ((Z n).mulVecLin q) a c i j)
      (u:=fun i j => actOne (values q) c a i j) b d (fun i j _ => h.act_Z _ _ _ _ (by omega)),
    jump_vanish (g:=fun i j => actOne (values q) c a i j)
      (fun i j _ => h.one_right _ _ _ _),add_zero]

theorem act_brown (a b c d : ℕ) (t : a+b+c+d=n) :
    values (brownColumn n q) a b c d = word (values q) a b c d := by
  simp only [brownColumn,LinearMap.comp_apply]
  rw [move_X _ _ _ _ _ t,h.act_Y _ _ _ _ (by omega),word,actThree,two]
  congr 1
  apply jump_change
  intro i j e
  exact h.act_Y _ _ _ _ (by omega)

theorem act_bracket (a b c d : ℕ) :
    bracket (values q) a b c d = delta (values q) a b c d := by
  unfold bracket frontComm backComm delta
  simp only [h.left,h.right]
  ring

theorem nil_brown (z : ∀ a b x y, nested (word (values q)) a b x y = 0) :
    allBrackets n (brownColumn n q) = 0 := by
  funext u
  have e := u.total
  change bracket (values (brownColumn n q)) u.a u.b u.c u.d = 0
  unfold bracket frontComm backComm
  repeat rw [h.act_brown _ _ _ _ (by omega)]
  have r := z u.d u.c u.b u.a
  unfold nested at r
  linear_combination -r

end Potential

#print axioms TasakaFour.Column.Curvature.Potential.act_brown
#print axioms TasakaFour.Column.Curvature.Potential.act_bracket
#print axioms TasakaFour.Column.Curvature.Potential.nil_brown
end
end TasakaFour.Column.Curvature
