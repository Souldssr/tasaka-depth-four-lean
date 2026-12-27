import FourJetOrbit

/-! # Reading the homogeneous terms of an alternating trace -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
open SliceForm Moments

def read (f : Slice) (n : ℕ) (x y : ℚ) : ℚ :=
  ray x y f n 0 0 / n.factorial

theorem read_formula (f : Slice) (n : ℕ) (x y : ℚ) :
    read f n x y = poly n (fun i => f i (n-i) / wt n i) x y := by
  rw [read,ray_formula,sum_div,poly]
  apply sum_congr rfl
  intro k hk
  have kn := Nat.le_of_lt_succ (mem_range.mp hk)
  have v : (n.choose k : ℚ) * wt n k = n.factorial := by
    unfold wt
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial kn
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [zero_add,zero_add,div_mul_eq_mul_div]
  apply (div_eq_div_iff hn (wt_pos n k).ne').mpr
  linear_combination (f k (n-k)*x^k*y^(n-k))*v

theorem read_zero (h : ∀ n x y, read f n x y = 0) : f = 0 := by
  funext i j
  have t (x y : ℚ) : poly (i+j) (fun k => f k (i+j-k) / wt (i+j) k) x y =
      poly (i+j) (fun _ => 0) x y := by
    rw [← read_formula,h]
    simp [poly]
  have e := coeff_eq t i (by omega)
  rw [show i+j-i=j by omega] at e
  exact (div_eq_zero_iff.mp e).resolve_right (wt_pos _ _).ne'

theorem read_orbit (f : Slice) (n : ℕ) (x y : ℚ) :
    read (orbit f) n x y = read f n x y + read f n y (x+y) - read f n x (y+x) := by
  have a (g h : Slice) (x y : ℚ) : read (g+h) n x y = read g n x y + read h n x y := by
    simp only [read,ray_formula,Pi.add_apply,mul_add,sum_add_distrib,add_div]
  have b (g h : Slice) (x y : ℚ) : read (g-h) n x y = read g n x y - read h n x y := by
    rw [read,ray_sub,sub_div,read,read]
  have c (g : Slice) (x y : ℚ) : read (turn g) n x y = read g n y (x+y) := by
    rw [read,ray_turn,turn,ray,read]
  have e (g : Slice) : read (flip g) n x y = read g n y x := by rw [read,ray_flip,flip,read]
  rw [orbit,b,a,c,e,c]

theorem sum_pairs (a : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ range (2*m+1), a k =
      ∑ j ∈ range (m+1), a (2*j) + ∑ j ∈ range m, a (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j => a (2*j)) (m+1),sum_range_succ (fun j => a (2*j+1)) m]
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    ring_nf

def positive (f : Slice) : Slice := fun i j => f (2*(i+1)) (2*(j+1))

def Even (f : Slice) : Prop := ∀ i j, i%2=1 ∨ j%2=1 → f i j = 0

theorem read_even (e : Even f) (r : ℕ) (x y : ℚ) :
    read f (2*r+4) x y = FaceConditions.encode r (positive f) x y +
      (f 0 (2*r+4) * y^(2*r+4) + f (2*r+4) 0 * x^(2*r+4)) / (2*r+4).factorial := by
  rw [read_formula,poly,show 2*r+4=2*(r+2) by omega,sum_pairs]
  have u : (∑ j ∈ range (r+2), f (2*j+1) (2*(r+2)-(2*j+1)) / wt (2*(r+2)) (2*j+1) *
      (x^(2*j+1)*y^(2*(r+2)-(2*j+1)))) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [e _ _ (by omega),zero_div,zero_mul]
  rw [u,add_zero,sum_range_succ,sum_range_succ',FaceConditions.encode]
  rw [add_assoc]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show 2*(r+2)-2*(i+1) = 2*(r-i+1) by omega,positive,wt,
      show 2*(r+2)-2*(i+1) = 2*(r-i+1) by omega]
    rfl
  · simp [wt,add_div,div_mul_eq_mul_div]

#print axioms TasakaFour.Column.Jet.read_zero
#print axioms TasakaFour.Column.Jet.read_even
end
end TasakaFour.Column.Jet
