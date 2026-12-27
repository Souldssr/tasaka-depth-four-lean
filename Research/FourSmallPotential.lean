import FourPascalCube
import FourBendLeading

/-! # Cutting off the last three arguments of a potential -/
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

structure Small (n h : ℕ) (G : Tensor) : Prop extends Potential G where
  bound : ∀ x a b c, h < c → G x a b c = 0
  wt : ∀ x a b c, G x a b c ≠ 0 → x+a+b+c=n
  nil : ∀ a b c d, nested (word G) a b c d = 0

theorem small_potential (hn : 4*h < n)
    (wt : ∀ x y a b, F x y a b ≠ 0 → x+y+a+b=n)
    (sym : ∀ x y a b, F x y a b = F x y b a)
    (jac : ∀ b, Jacobi (fun x y z => F x y z b))
    (eqn : ClosedEq F) (bound : ∀ x a b c, h < c → F x a b c = 0) :
    ∃ G : Tensor, Small n h G ∧ delta G = F := by
  let G : Tensor := fun x y a b => if h < x then F x y a b else 0
  have cap (x y a b : ℕ) (u : h < a) : F x y a b = 0 := by
    rw [sym,bound _ _ _ _ u]
  have l (x y a b : ℕ) (t : h < x) : F x y a b = F x a y b := by
    have z := (jac b).cycle x y a
    rw [cap y a x b t,(jac b).swap a x y] at z
    linarith
  have pot : Potential G := by
    constructor
    · intro x y a b
      dsimp only [G]
      split
      · exact l x y a b (by assumption)
      rfl
    intro x y a b
    simp only [G,sym x y a b]
  have sol : delta G = F := by
    funext x y a b
    simp only [delta,G]
    split_ifs with t u v
    · rw [l x y a b t,cap x a y b u,l y x a b u,cap y a x b t,sub_zero]
    · rw [sub_zero]
    · rw [zero_sub,(jac b).swap x y a]
    rw [sub_zero]
    by_contra! hv
    have e := wt x y a b (Ne.symm hv)
    have i : a ≤ h := le_of_not_gt fun ha => hv (cap x y a b ha).symm
    have j : b ≤ h := le_of_not_gt fun hb => hv (bound x y a b hb).symm
    omega
  refine ⟨G,⟨pot,?_,?_,pot.closed_iff.mp (by rw [sol]; exact eqn)⟩,sol⟩
  · intro x a b c v
    simp [G,bound x a b c v]
  intro x a b c z
  dsimp only [G] at z
  split at z
  · exact wt _ _ _ _ z
  contradiction

theorem small_two {x : ℕ} (hx : h ≤ x) (a : ℕ) (g : Slice) (w : ℕ → ℚ)
    (cap : ∀ i j, h < j → g i j = 0)
    (value : ∀ i ≤ h, g (h+a+x-i) i = w i) :
    two g (h+a) x = evenRow h w a := by
  trans ∑ i ∈ range (h+a+1), bin (h+a) i * g (h+a+x-i) i
  · rw [two,jump,sum_range_succ,add_comm (g x _),show bin (h+a) (h+a)=1 by simp [bin],
      one_mul,Nat.add_sub_cancel_left]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [cap i _ (by omega),sub_zero]
  trans ∑ i ∈ range (h+1), bin (h+a) i * g (h+a+x-i) i
  · symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    have := mt mem_range.mpr hi
    rw [cap _ _ (by omega),mul_zero]
  unfold evenRow series
  apply sum_congr rfl
  intro i hi
  rw [value i (by have := mem_range.mp hi; omega),bin,
    show 2*(h+a+1)=2*h+2+2*a by omega,show 2*(i+1)=2+2*i by omega]

#print axioms TasakaFour.Column.Curvature.small_potential
#print axioms TasakaFour.Column.Curvature.small_two
end
end TasakaFour.Column.Curvature
