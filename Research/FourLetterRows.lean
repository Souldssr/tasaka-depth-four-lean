import FourSmallPotential

/-! # Evaluation in the range where the three actions commute -/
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

namespace Small
def entry (n : ℕ) (G : Tensor) (i j k : ℕ) := G (n-i-j-k) i j k
def row1 (n h : ℕ) (G : Tensor) (a j k : ℕ) :=
  evenRow h (fun i => entry n G i j k) a
def row2 (n h : ℕ) (G : Tensor) (a b k : ℕ) :=
  evenRow h (fun j => row1 n h G a j k) b
def row3 (n h : ℕ) (G : Tensor) (a b c : ℕ) :=
  evenRow h (row2 n h G a b) c

variable (g : Small n h G)
include g

theorem swap12 (a b c : ℕ) : row3 n h G a b c = row3 n h G b a c := by
  simp only [row3,row2,row1,evenRow,series,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [entry,entry,g.left _ i j k,show n-i-j-k=n-j-i-k by omega]
  ring

theorem swap23 (a b c : ℕ) : row3 n h G a b c = row3 n h G a c b := by
  simp only [row3,row2,row1,evenRow,series,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  rw [entry,entry,g.right _ i j k,show n-i-j-k=n-i-k-j by omega]
  ring

theorem row1_eq (a j k x : ℕ) (hx : h ≤ x) (e : h+a+x+j+k=n) :
    actOne G x (h+a) j k = row1 n h G a j k := by
  apply small_two hx
  · intro i u v
    rw [g.left,g.right _ j u k,g.bound _ _ _ _ v]
  intro i hi
  rw [entry,show h+a+x-i=n-i-j-k by omega]

theorem one_zero (a i j k : ℕ) (v : h < k) : actOne G i a j k = 0 := by
  simp [actOne,two,jump,g.bound _ _ _ k v]

theorem row2_eq (a b k x : ℕ) (hx : h ≤ x) (e : h+a+(h+b)+x+k=n) :
    actTwo G x (h+a) (h+b) k = row2 n h G a b k := by
  apply small_two hx
  · intro i j v
    rw [g.one_right,g.one_zero _ _ _ _ v]
  intro j hj
  exact g.row1_eq _ _ _ _ (by omega) (by omega)

theorem two_zero (a b i j : ℕ) (v : h < j) : actTwo G i a b j = 0 := by
  simp [actTwo,two,jump,g.one_zero _ _ _ j v]

theorem evaluate (a b c d : ℕ) (e : 4*h+a+b+c+d=n) :
    word G (h+a) (h+b) (h+c) (h+d) = row3 n h G a b c := by
  unfold word actThree row3
  apply small_two (show h ≤ h+d by omega)
  · exact fun i j => g.two_zero _ _ i j
  intro k hk
  exact g.row2_eq _ _ _ _ (by omega) (by omega)

theorem reflect (a b c d : ℕ) (e : 4*h+a+b+c+d=n) :
    row3 n h G a b c = row3 n h G a b d := by
  have t := g.nil (h+a) (h+b) (h+c) (h+d)
  unfold nested at t
  rw [g.evaluate _ _ _ _ e,g.evaluate _ _ _ _ (by omega),g.evaluate _ _ _ _ (by omega),
    g.evaluate _ _ _ _ (by omega),g.evaluate _ _ _ _ (by omega),g.evaluate _ _ _ _ (by omega),
    g.evaluate _ _ _ _ (by omega),g.evaluate _ _ _ _ (by omega),
    g.swap23 a d c,g.swap23 b d c,g.swap12 d c b] at t
  linarith

end Small
#print axioms TasakaFour.Column.Curvature.Small.evaluate
#print axioms TasakaFour.Column.Curvature.Small.reflect
end
end TasakaFour.Column.Curvature
