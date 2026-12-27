import FourFischer

/-!
# Shifting a homogeneous binary form and the invariant pairing

Under a cyclic change of the three coordinates x, y, -x-y, the coordinates
u=(x+y)/2, v=(x-y)/2 carry an invariant form with weights 3^(n-k).
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

variable {n m : ℕ} {a b c d : Seq}

def up (n i : ℕ) (a : Seq) : Seq := fun k => if i ≤ k ∧ k ≤ n+i then a (k-i) else 0

theorem up_sum (i j : ℕ) (h : i+j=m) (a : Seq) (f : ℕ → ℚ → ℚ)
    (z : ∀ k, f k 0 = 0) :
    (∑ k ∈ range (n+m+1), f k (up n i a k)) =
      ∑ k ∈ range (n+1), f (k+i) (a k) := by
  let s := (range (n+m+1)).filter fun k => i≤k ∧ k≤n+i
  have e : (∑ k ∈ range (n+m+1), f k (up n i a k)) =
      ∑ k ∈ s, f k (a (k-i)) := by
    unfold s
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    unfold up
    split <;> simp [*]
  rw [e]
  symm
  apply sum_bij (fun k _ => k+i)
  · intro k hk
    have := mem_range.mp hk
    simp only [s,mem_filter,mem_range]
    omega
  · intro k _ l _ e
    omega
  · intro k hk
    have := (mem_filter.mp hk).2
    exact ⟨k-i,mem_range.mpr (by omega),by omega⟩
  · intro k _
    rw [Nat.add_sub_cancel]

theorem poly_up (i j : ℕ) (h : i+j=m) (a : Seq) (x y : ℚ) :
    poly (n+m) (up n i a) x y = x^i*y^j*poly n a x y := by
  rw [poly,up_sum i j h a (fun k t => t * (x^k * y^(n+m-k))) (by simp),poly,mul_sum]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [show n+m-(k+i)=n-k+j by omega,pow_add,pow_add]
  ring

def tilt (n : ℕ) (a : Seq) : Seq := fun k => 3^(n-k) * a k

theorem poly_tilt (n : ℕ) (a : Seq) (x y : ℚ) :
    poly n (tilt n a) x y = poly n a x (3*y) := by
  unfold poly tilt
  apply sum_congr rfl
  intro i _
  rw [mul_pow]
  ring

def norm (n : ℕ) (a : Seq) := inner n a (tilt n a)

theorem norm_rotate (ε : ℚ) (he : ε^2=1)
    (ha : ∀ x y, poly n b x y = poly n a ((-x-ε*y)/2) ((3*ε*x-y)/2)) :
    norm n b = norm n a := by
  apply adjoint (a := a) (b := tilt n b) (c := b) (d := tilt n a)
    (-1/2) (-ε/2) (3*ε/2) (-1/2)
  · intro x y
    rw [ha]
    congr 1 <;> ring
  · intro x y
    rw [poly_tilt,poly_tilt,ha]
    congr 1
    · linear_combination -3*x/4 * he
    · linear_combination -9*y/4 * he

def Cyclic (n : ℕ) (a : Seq) := ∀ x y,
    poly n a ((-x-y)/2) ((3*x-y)/2) = poly n a x y

theorem Cyclic.other (h : Cyclic n a) (x y : ℚ) :
    poly n a ((-x+y)/2) ((-3*x-y)/2) = poly n a x y := by
  rw [← h x y,← h ((-x-y)/2) ((3*x-y)/2)]
  congr 1 <;> ring

theorem Cyclic.isotropy (h : Cyclic n a) :
    norm (n+1) (up n 0 a) = 3 * norm (n+1) (up n 1 a) := by
  let X := up n 1 a
  let Y := up n 0 a
  have px (x y : ℚ) : poly (n+1) X x y = x * poly n a x y := by
    simpa [X] using poly_up (n:=n) 1 0 (m:=1) rfl a x y
  have py (x y : ℚ) : poly (n+1) Y x y = y * poly n a x y := by
    simpa [Y] using poly_up (n:=n) 0 1 (m:=1) rfl a x y
  let f (ε : ℚ) : Seq := fun k => (-X k - ε*Y k)/2
  have t (ε x y : ℚ) :
      poly (n+1) (f ε) x y = (-x-ε*y)/2 * poly n a x y := by
    have l : poly (n+1) (f ε) x y =
        (-poly (n+1) X x y - ε*poly (n+1) Y x y)/2 := by
      rw [poly,poly,poly,← sum_neg_distrib,mul_sum,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro i _
      unfold f
      ring
    rw [l,px,py]
    ring
  have t₁ : norm (n+1) (f 1) = norm (n+1) X := by
    apply norm_rotate 1 (by norm_num)
    intro x y
    rw [t,px,one_mul,mul_one,h x y]
  have t₂ : norm (n+1) (f (-1)) = norm (n+1) X := by
    apply norm_rotate (-1) (by norm_num)
    intro x y
    rw [t,px,neg_one_mul,mul_neg_one,sub_neg_eq_add,h.other x y]
  have e : 2*norm (n+1) (f 1) + 2*norm (n+1) (f (-1)) =
      norm (n+1) X + norm (n+1) Y := by
    unfold norm inner
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold tilt f
    ring
  change norm (n+1) Y = 3 * norm (n+1) X
  linarith only [t₁,t₂,e]

def energy (n : ℕ) (a : Seq) (k : ℕ) : ℚ := wt n k * a k ^ 2

theorem energy_nonneg (n : ℕ) (a : Seq) (k : ℕ) : 0 ≤ energy n a k :=
  mul_nonneg (wt_pos _ _).le (sq_nonneg _)

def Centered (n : ℕ) (a : Seq) : Prop :=
  ∑ k ∈ range (n+1), ((k:ℚ)-(n-k:ℕ)) * 3^(n-k) * energy n a k = 0

theorem Cyclic.centered (h : Cyclic n a) : Centered n a := by
  have e := h.isotropy
  have t : 3 * norm (n+1) (up n 1 a) - norm (n+1) (up n 0 a) =
      3 * ∑ k ∈ range (n+1), ((k:ℚ)-(n-k:ℕ)) * 3^(n-k) * energy n a k := by
    let f (k : ℕ) (v : ℚ) := wt (n+1) k * v * (3^(n+1-k)*v)
    change 3 * (∑ k ∈ range (n+1+1), f k (up n 1 a k)) -
        (∑ k ∈ range (n+1+1), f k (up n 0 a k)) = _
    rw [up_sum 1 0 rfl a f (by simp [f]),up_sum 0 1 rfl a f (by simp [f]),mul_sum,
      ← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold f energy wt
    simp only [Nat.add_zero]
    rw [show n+1-(i+1)=n-i by omega,show n+1-i=n-i+1 by omega,
      Nat.factorial_succ i,Nat.factorial_succ (n-i),pow_succ]
    push_cast
    ring
  unfold Centered
  linarith only [t,e]

#print axioms TasakaFour.SliceForm.Cyclic.centered

end
end TasakaFour.SliceForm
