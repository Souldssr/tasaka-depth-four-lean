import FourLetterRows

/-! # Lower bound for the largest letter in the last pair of a live bracket -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
open Pascal
variable {h : ℕ}

theorem Small.vanish (g : Small n h G) (hn : 7*h < n) (x i j k : ℕ) :
    G x i j k = 0 := by
  have H := cube_zero (n:=n-4*h) (h:=h) (by omega) (Small.row2 n h G)
    (fun a b c => (g.swap12 a b c).trans ((g.swap23 b a c).trans (g.swap12 b c a)))
    g.swap23 (fun a b c d v => g.reflect a b c d (by omega))
  by_contra z
  have e := g.wt x i j k z
  have hi : i ≤ h := le_of_not_gt fun u => z (by
    rw [g.left,g.right _ j i k,g.bound _ _ _ _ u])
  have hj : j ≤ h := le_of_not_gt fun u => z (by rw [g.right,g.bound _ _ _ _ u])
  have hk : k ≤ h := le_of_not_gt fun u => z (g.bound _ _ _ _ u)
  have y : Small.entry n G i j k = 0 := by
    refine evenRow_zero (h:=h) (w:=fun i => Small.entry n G i j k) ?_ i hi
    intro a ha
    change Small.row1 n h G a j k = 0
    refine evenRow_zero (h:=h) (w:=fun j => Small.row1 n h G a j k) ?_ j hj
    exact fun b hb => H a ha b hb k hk
  rw [Small.entry,show n-i-j-k=x by omega] at y
  exact z y

theorem last_letter (hn : 7*h < n)
    (wt : ∀ x y a b, F x y a b ≠ 0 → x+y+a+b=n)
    (sym : ∀ x y a b, F x y a b = F x y b a)
    (jac : ∀ b, Jacobi (fun x y z => F x y z b))
    (eqn : ClosedEq F) (z : ¬∀ x y a b, F x y a b = 0) :
    ∃ x y a b, h < b ∧ F x y a b ≠ 0 := by
  by_contra! small
  obtain ⟨G,g,rfl⟩ := small_potential (show 4*h < n by omega) wt sym jac eqn small
  apply z
  intro x y a b
  rw [delta,g.vanish hn,g.vanish hn,sub_zero]

theorem System.high (p : System n F) (hn : 0 < n) (live : ¬∀ x y a b, F x y a b = 0) :
    ∃ x y a b, n ≤ 7*b ∧ F x y a b ≠ 0 := by
  obtain ⟨x,y,a,b,l,e⟩ := last_letter (n:=n) (h:=(n-1)/7) (by omega) p.wt p.sym p.jac p.eqn live
  exact ⟨x,y,a,b,by omega,e⟩

theorem MarkWitness.high (w : MarkWitness q) (hn : 0 < n) :
    ∃ x y a b, n ≤ 7*b ∧ bracket (values q) x y a b ≠ 0 := by
  have e := closed_eq (equation_of_column w.eqn) (unbounded_box q) w.sym
  obtain ⟨x,y,a,b,l,v⟩ := last_letter (n:=n) (h:=(n-1)/7) (by omega)
    (fun _ _ _ _ v => (bracket_bound (unbounded_box q) _ _ _ _ v).1)
    w.sym (bracket_jac _) e w.live
  exact ⟨x,y,a,b,by omega,v⟩

#print axioms TasakaFour.Column.Curvature.Small.vanish
#print axioms TasakaFour.Column.Curvature.last_letter
#print axioms TasakaFour.Column.Curvature.System.high
#print axioms TasakaFour.Column.Curvature.MarkWitness.high
end
end TasakaFour.Column.Curvature
