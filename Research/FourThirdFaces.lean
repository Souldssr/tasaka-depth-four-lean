import FourThirdNear

/-! # At distance two from the first pair the last two slices are symmetric -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

def SymEnd (q : Rows n) (d : ℕ) : Prop := ∀ i j k,
    values q i j k d = values q j i k d ∧ values q i j k d = values q i k j d

theorem SymEnd.front (s : SymEnd q D) (i j k : ℕ) : frontComm (values q) i j k D = 0 := by
  unfold frontComm
  linear_combination (s i j k).1 - (s k i j).2

namespace ThirdWitness
variable (w : ThirdWitness q) (p : Peaks q A B C D)
include w p

theorem far_bound (hd : 4 ≤ D) (a : A+2 ≤ D) (b : B+2 ≤ D) : HighThird q C := by
  have := w.penultimate p hd a b
  refine ⟨w.eqn,w.sym,?_,by omega,w.edge.clear C (by omega)⟩
  intro i j k d z
  have := p.val _ _ _ _ z
  omega

theorem far_faces (hd : 4 ≤ D) (a : A+2 ≤ D) (b : B+2 ≤ D) :
    SymEnd q D ∧ SymEnd q C ∧
      (∀ x y t, values q x y C (t+1) = bin (t+1) t * values q x y t D) ∧
      (∀ x y k, values q x y k D ≠ 0 → x+4 ≤ D ∧ y+4 ≤ D ∧ k+4 ≤ D) := by
  have h := w.far_bound p hd a b
  obtain ⟨hc,_⟩ := w.penultimate p hd a b
  subst D
  refine ⟨fun i j k => ⟨h.bound.symm h.sym _ i j k (by omega),h.upper i j k⟩,
    fun i j k => ⟨h.at_last i j k,sub_eq_zero.mp (h.middle w.third j k i)⟩,h.link w.third,?_⟩
  intro x y k ne
  have lo (i j r : ℕ) (e : values q i j r (C+1) ≠ 0) : r+4 ≤ C+1 := by
    by_contra bad
    exact e (h.upper_short _ _ _ (by omega))
  refine ⟨lo y k x ?_,lo x k y ?_,lo x y k ne⟩
  · rwa [h.upper y k x,h.bound.symm h.sym _ y x k (by omega)]
  rwa [h.upper x k y]

theorem far_interior (hd : 4 ≤ D) (a : A+2 ≤ D) (b : B+2 ≤ D) :
    ∃ x y k, values q x y k D ≠ 0 ∧ x+y+k+D=n ∧
       x+4 ≤ D ∧ y+4 ≤ D ∧ k+4 ≤ D ∧ (0 < x ∨ 9*(y+1) > 4*k+9) := by
  obtain ⟨v,nv,vd⟩ := p.last
  rw [← values_at q v,vd] at nv
  have h := (w.far_faces p hd a b).2.2.2 _ _ _ nv
  have e := v.total
  refine ⟨v.a,v.b,v.c,nv,by omega,h.1,h.2.1,h.2.2,?_⟩
  by_contra! bad
  have := w.penultimate p hd a b
  have z := (w.upper v.c C (v.b+1) (by omega) (by omega) (by omega) bad.2).1
  rw [Nat.add_sub_cancel,show C+1=D by omega] at z
  exact nv (by rw [show v.a=0 by omega,z])

theorem far_size (hd : 4 ≤ D) (a : A+2 ≤ D) (b : B+2 ≤ D) :
    D+2 ≤ n ∧ n+12 ≤ 4*D := by
  obtain ⟨x,y,k,z,wt,hx,hy,hk,t⟩ := w.far_interior p hd a b
  have u := (w.far_faces p hd a b).1
  have lo (i j r : ℕ) (ne : values q i j r D ≠ 0) : 0 < i ∨ 0 < j := by
    by_contra! bad
    have := w.penultimate p hd a b
    have sm := (unbounded_box q _ _ _ _ ne).1
    have bound := (w.far_faces p hd a b).2.2.2 _ _ _ ne
    have v := (w.upper r C 1 (by omega) le_rfl (by omega) (by omega)).1
    exact ne (by rw [show i=0 by omega,show j=0 by omega,← this.1]; exact v)
  have t1 := lo x y k z
  have t2 := lo x k y (by rwa [(u x k y).2])
  have t3 := lo y k x (by rwa [(u y k x).2,(u y x k).1])
  omega

end ThirdWitness

#print axioms TasakaFour.Column.Curvature.ThirdWitness.far_faces
#print axioms TasakaFour.Column.Curvature.ThirdWitness.far_size
end
end TasakaFour.Column.Curvature
