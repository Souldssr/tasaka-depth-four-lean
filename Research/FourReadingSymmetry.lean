import FourReadingPlanes

/-! # Permutation invariance of the remainder on the hyperplane -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}
variable {U : Q4}

def residue (n : ℕ) (F : Tensor) (U : Q4) (t : ℚ) : Q4 := fun a b c d =>
  joint n F t a b c d - U t (a+b) (a-b) (c-d)

namespace planeSum
variable (h : System n F) (u : planeSum n F U)

theorem end_sym (n : ℕ) {F : Tensor} (p : System n F) (a b c d : ℚ) :
    base n F a b c d = base n F a b d c := by
  rw [base,four_back,four_second _ _ a c d b,four_back _ (positive F) a b d c]
  have q : (fun i j k l => positive F i j l k) = positive F := by
    funext i j k l
    exact back p _ _ _ _
  exact congrArg (fun G : Tensor => four (n+4) (fun i j k l => G i l j k) a d c b) q

include h u in
theorem sw (t a b c d : ℚ) :
    residue n F U t a b c d = residue n F U t b a c d := by
  have z : endPair n F a b = endPair n F b a := by
    funext x y
    exact end_sym n h _ _ _ _
  have v : reading n F t a b c d = reading n F t b a c d := by
    unfold reading pairShift
    ring
  rw [residue,residue,joint,joint,v]
  simp only [reading,z]
  rw [
    add_comm a b,show a-b= -(b-a) by ring,(u.1 t).snd]

include u in
theorem reverse (t a b c d : ℚ) (v : a+b+c+d=0) :
    residue n F U t a b c d = residue n F U t c d a b := by
  rw [residue,residue,joint,joint,add_comm (reading _ _ _ _ _ _ _),
    show a+b= -(c+d) by linarith,(u.1 t).fst,(u.1 t).last]

include u in
theorem cross (t a b c d : ℚ) (v : a+b+c+d=0) :
    residue n F U t a b c d = residue n F U t a d c b := by
  unfold residue
  linear_combination u.2.2.2 t a b c d v

include h u in
theorem neg (t a b c d : ℚ) :
    residue n F U t (-a) (-b) (-c) (-d) = residue n F U t a b c d := by
  have e : joint n F t (-a) (-b) (-c) (-d) = joint n F t a b c d := by
    rw [together_eval h,together_eval h]
    simp only [four,tri,pile,mono_neg]
  rw [residue,residue,e,show -a+ -b= -(a+b) by ring,show -a- -b= -(a-b) by ring,
    show -c- -d= -(c-d) by ring,(u.1 t).fst,(u.1 t).snd,(u.1 t).trd]

include h u

theorem last (t a b c d : ℚ) (v : a+b+c+d=0) :
    residue n F U t a b c d = residue n F U t a b d c := by
  rw [u.reverse _ _ _ _ _ v,u.sw h t c d,u.reverse t d c _ _ (by linarith)]

theorem exchange (t a b c d : ℚ) (v : a+b+c+d=0) :
    residue n F U t a b c d = residue n F U t a c b d := by
  rw [u.last h _ _ _ _ _ v,u.cross _ _ _ _ _ (by linarith),u.last h _ _ _ _ _ (by linarith)]

end planeSum
#print axioms TasakaFour.Column.Pentagon.planeSum.exchange
end
end TasakaFour.Column.Pentagon
