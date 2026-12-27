import FourSquareSplit

/-! # Only one symmetric polynomial survives on the plane -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def PlaneForm (R : Q4) (U : Q3) : Prop :=
  ∀ p q r s : ℚ, p+q+r+s=0 →
    R p r q s = U (p+q) (p-q) (r-s) - U (p+s) (p-s) (r-q)

theorem read_frame {U S : Q3} (d : ℕ) (G : Tensor)
    (u : Total U) (v : Total S) (e : frame d G = vertex U + BrownThree.edge S)
    (p q r s : ℚ) (c : p+q+r+s=0) :
    matchPair (four d G) p q r s = U (p+q) (p-q) (r-s) + S (p+r) (p+s) (p+q) := by
  have a : matchPair (four d G) p q r s = frame d G (-p) (-p-r) s := by
    rw [frame,show -p-r-s=q by linarith,show -p-(-p-r)=r by ring]
    simp only [matchPair,four,tri,pile,mono_neg]
  rw [a,e]
  simp only [Pi.add_apply,vertex,BrownThree.edge]
  rw [show -p+(-p-r)-s= -(p-q) by linarith,show - -p+(-p-r)+s= -(r-s) by ring,
    show -p-(-p-r)+s= -(p+q) by linarith,show -p-r= -(p+r) by ring,
    show -p-s= -(p+s) by ring,u.fst,u.snd,u.trd,v.fst,v.snd,v.trd,
    u.last (p-q),u.exch (p-q)]

theorem on_plane (h : System n F) (d b : ℕ) :
    ∃ U : Q3, H (2*d) U ∧ Total U ∧ PlaneForm (four d (tensor F b)) U := by
  obtain ⟨U,S,u,w,_,v,e⟩ := frame_split h d b
  refine ⟨U,u,w,?_⟩
  intro p q r s c
  rw [← (four_law h d b).recover p q r s,read_frame d _ w v e p q r s c,
    read_frame d _ w v e p s r q (by linarith),v.last (p+r) (p+s)]
  ring

#print axioms TasakaFour.Column.Square.on_plane
end
end TasakaFour.Column.Square
