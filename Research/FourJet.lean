import FourHeadNode

/-! # Directional shifts on divided-power coefficients -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}

def dir (a b : ℚ) (f : Slice) : Slice := fun i j => a * f (i+1) j + b * f i (j+1)

def ray (a b : ℚ) (f : Slice) : ℕ → Slice
  | 0 => f
  | n+1 => dir a b (ray a b f n)

def turn (f : Slice) : Slice := fun i j => ray 1 1 f j 0 i

def flip (f : Slice) : Slice := fun i j => f j i

theorem dir_comm (a b c d : ℚ) (f : Slice) :
    dir a b (dir c d f) = dir c d (dir a b f) := by
  funext i j
  simp only [dir]
  ring

theorem ray_dir (a b c d : ℚ) (f : Slice) (n : ℕ) :
    ray a b (dir c d f) n = dir c d (ray a b f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ray,ih,ray,dir_comm]

theorem ray_mix (a b c d : ℚ) (f g : Slice) (n i j : ℕ) :
    ray a b (fun x y => c * f x y + d * g x y) n i j =
      c * ray a b f n i j + d * ray a b g n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [ray,dir,ih]
    ring

theorem ray_sub (a b : ℚ) (f g : Slice) (n i j : ℕ) :
    ray a b (f - g) n i j = ray a b f n i j - ray a b g n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [ray,dir,ih]
    ring

theorem dir_turn (a b : ℚ) (f : Slice) :
    dir a b (turn f) = turn (dir b (a+b) f) := by
  funext i j
  change a * ray 1 1 f j 0 (i+1) + b * ray 1 1 f (j+1) 0 i = ray 1 1 (dir b (a+b) f) j 0 i
  rw [ray_dir,ray]
  simp only [dir]
  ring

theorem turn_dir (a b : ℚ) (f : Slice) :
    turn (dir a b f) = dir (b-a) a (turn f) := by
  rw [dir_turn,sub_add_cancel]

theorem dir_flip (a b : ℚ) (f : Slice) :
    dir a b (flip f) = flip (dir b a f) := by
  funext i j
  simp only [dir,flip]
  ring

theorem ray_turn (a b : ℚ) (f : Slice) (n : ℕ) :
    ray a b (turn f) n = turn (ray b (a+b) f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ray,ih,dir_turn,ray]

theorem ray_flip (a b : ℚ) (f : Slice) (n : ℕ) :
    ray a b (flip f) n = flip (ray b a f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ray,ih,dir_flip,ray]

theorem ray_formula (a b : ℚ) (f : Slice) (n i j : ℕ) :
    ray a b f n i j =
      ∑ k ∈ range (n+1), (n.choose k : ℚ) * a^k * b^(n-k) * f (i+k) (j+(n-k)) := by
  induction n generalizing i j with
  | zero => simp [ray]
  | succ n ih =>
    rw [ray,dir,ih,ih,mul_sum,mul_sum]
    let C (k : ℕ) := ((n+1).choose k : ℚ) * a^k * b^(n+1-k) * f (i+k) (j+(n+1-k))
    let U (k : ℕ) := a * ((n.choose k : ℚ)*a^k*b^(n-k)*f (i+1+k) (j+(n-k)))
    let V (k : ℕ) := b * ((n.choose k : ℚ)*a^k*b^(n-k)*f (i+k) (j+1+(n-k)))
    change (∑ k ∈ range (n+1), U k) + (∑ k ∈ range (n+1), V k) =
      ∑ k ∈ range (n+1+1), C k
    have t : (∑ k ∈ range n, U k) + (∑ k ∈ range n, V (k+1)) =
        ∑ k ∈ range n, C (k+1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      simp only [U,V,C,Nat.choose_succ_succ,Nat.cast_add,show i+1+k=i+(k+1) by omega,
        show n+1-(k+1)=n-k by omega,show j+1+(n-(k+1))=j+(n-k) by omega,pow_succ]
      rw [show b^(n-k)=b^(n-(k+1))*b by rw [← pow_succ]; congr 1; omega]
      ring
    have w : U n = C (n+1) := by simp [U,C,pow_succ,add_comm,add_left_comm]; ring
    have z : V 0 = C 0 := by simp [V,C,pow_succ,add_comm,add_left_comm]; ring
    rw [sum_range_succ U,sum_range_succ' V,sum_range_succ C,sum_range_succ' C,w,z]
    linear_combination t

#print axioms TasakaFour.Column.Jet.ray_turn
#print axioms TasakaFour.Column.Jet.ray_formula
end
end TasakaFour.Column.Jet
