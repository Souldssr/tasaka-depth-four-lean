import FourMarkRead
import FourBinaryFamily

/-!
# The two middle maxima are tied or both strictly below the last one

For this test the input on the third face must be compared with
the input on the first one. If the latter vanishes, ordinary
symmetry on the third face is enough.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m : ℕ}

def BalancedMark (f : Tensor) (m : ℕ) : Prop :=
  ∀ i j k, f i j m k - f j i m k = f m i j k - f m j i k

theorem binary_iff_balanced (e : Equation n f) (b : Box n m f) :
    headBinary f m ↔ BalancedMark f m := by
  rw [binary_iff_middle e b]
  unfold BalancedMark middleFace frontComm
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
    ⟨fun v => by linear_combination -v,fun v => by linear_combination -v⟩

theorem SimpleFace.balanced (p : SimpleFace f m) : BalancedMark f m := by
  intro i j k
  rw [p.across,p.across]
  ring

namespace MarkRead
variable (w : MarkRead q)
include w

theorem simple (b : Box n m (values q)) (hm : 3≤m) :
    SimpleFace (values q) m ↔ BalancedMark (values q) m :=
  ⟨SimpleFace.balanced,fun h => simple_of_binary w.eqn b w.sym hm w.faceRead
    ((binary_iff_balanced (equation_of_column w.eqn) b).mpr h)⟩

variable (p : Peaks q A B C D)
include p

theorem last_box (a : A < D) : Box n D (values q) := by
  intro i j k d ne
  have := p.val _ _ _ _ ne
  have := p.caps w.eqn
  exact ⟨(unbounded_box q _ _ _ _ ne).1,by omega,by omega,by omega,by omega⟩

theorem last_simple (a : A < D) (h : 3≤D) :
    SimpleFace (values q) D ↔ ThirdEven q D := by
  rw [w.simple (w.last_box p a) h]
  have z (x y r : ℕ) : values q D x y r = 0 :=
    not_not.mp fun ne => a.not_ge (p.val _ _ _ _ ne).1
  unfold BalancedMark ThirdEven
  simp only [Recovery.third,z,sub_self,sub_eq_zero]

theorem tied (a : A < D) (h : 3≤D) : B=D ↔ C=D := by
  constructor
  · intro eq
    by_contra ne
    have c := (p.caps w.eqn).2
    have z (i j k : ℕ) : values q i j D k = 0 :=
      not_not.mp fun v => ne (le_antisymm c (p.val _ _ _ _ v).2.2.1)
    have v := (w.last_simple p a h).mpr (by
      intro x y r
      simp only [Recovery.third,z])
    obtain ⟨u,t,s⟩ := p.second
    have y := (v.without_third z u.a u.c u.d).2
    rw [← eq,← s,values_at] at y
    exact t y
  intro eq
  by_contra ne
  have b : B < D := by have := p.caps w.eqn; omega
  have t := (w.last_simple p a h).mpr (third_symm w.eqn p b)
  obtain ⟨u,v,s⟩ := p.third
  rw [← values_at q u,s,eq,t.across,transit,transit] at v
  have z (x y j k : ℕ) (e : x=D ∨ y=D) : values q x y j k = 0 :=
    not_not.mp fun v => by have := p.val _ _ _ _ v; omega
  exact v (by rw [z _ _ _ _ (by omega),z _ _ _ _ (by omega),z _ _ _ _ (by omega),
    z _ _ _ _ (by omega)]; ring)

end MarkRead

#print axioms TasakaFour.Column.Curvature.binary_iff_balanced
#print axioms TasakaFour.Column.Curvature.MarkRead.last_simple
#print axioms TasakaFour.Column.Curvature.MarkRead.tied
end
end TasakaFour.Column.Curvature
