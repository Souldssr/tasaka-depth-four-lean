import FourJointExpansion

/-! # The first symmetric part of the sum of opposite readings -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

def planeSum (n : ℕ) (F : Tensor) (U : Q4) :=
  (∀ t, Total (U t)) ∧
  (∀ t x y, U t x y y = U t y x x) ∧
  (∀ t x, U t x x x = 0 ∧ U t x 0 0 = 0 ∧ U t 0 x x = 0) ∧
  (∀ t a b c d, a+b+c+d=0 →
    joint n F t a b c d - joint n F t a d c b =
      U t (a+b) (a-b) (c-d) - U t (a+d) (a-d) (c-b))

theorem planes (h : System n F) : ∃ U, planeSum n F U := by
  have hR (r : ℕ) : ∃ U, Total U ∧ PlaneForm (four (n+3-r) (tensor F r)) U ∧
      (∀ x y, U x y y = U y x x) ∧
      (∀ x, U x x x = 0 ∧ U x 0 0 = 0 ∧ U 0 x x = 0) := by
    by_cases w : r < n+3
    · obtain ⟨U,_,u,p,d,z⟩ := symmetric_plane h (n+3-r) r (by omega)
      exact ⟨U,u,p,d,z⟩
    refine ⟨0,⟨⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl⟩,?_,fun _ _ => rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
    intro a b c d _
    rw [show n+3-r=0 by omega]
    simp [four,tri,pile,tensor,Square.extend]
  choose U u p g z using hR
  let K : Q4 := fun t x y z => ∑ r ∈ range (n+4), U r x y z * mono (r+1) t
  refine ⟨K,?_,?_,?_,?_⟩
  · intro t
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> intro x y z <;> unfold K <;>
      apply sum_congr rfl <;> intro r _ <;> congr 1
    · exact (u r).fst _ _ _
    · exact (u r).snd _ _ _
    · exact (u r).trd _ _ _
    · exact (u r).exch _ _ _
    · exact (u r).last _ _ _
  · intro t x y
    unfold K
    apply sum_congr rfl
    intro r _
    rw [g]
  · intro t x
    have a (r : ℕ) := (z r x).1
    have b (r : ℕ) := (z r x).2.1
    have c (r : ℕ) := (z r x).2.2
    simp [K,a,b,c]
  intro t a b c d v
  rw [joint_diff h]
  unfold K
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [p r a b c d v,sub_mul]

#print axioms TasakaFour.Column.Pentagon.planes
end
end TasakaFour.Column.Pentagon
