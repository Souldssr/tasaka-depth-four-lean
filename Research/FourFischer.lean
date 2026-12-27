import BrownHom

/-!
# Factorial pairing on binary forms

The coefficient arrays are only read from 0 to n. The adjoint rule below
uses the reproducing kernel (s x + t y)^n, so it applies to arbitrary
matrices, including singular ones.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

abbrev Seq := ℕ → ℚ
abbrev Binary := ℚ → ℚ → ℚ

def poly (n : ℕ) (a : Seq) (x y : ℚ) : ℚ :=
  ∑ k ∈ range (n+1), a k * (x^k * y^(n-k))

def wt (n k : ℕ) : ℚ := (k.factorial : ℚ) * (n-k).factorial
def inner (n : ℕ) (a b : Seq) : ℚ := ∑ k ∈ range (n+1), wt n k * a k * b k

variable {n : ℕ} {a b c d : Seq}

theorem wt_pos (n k : ℕ) : 0 < wt n k := by
  unfold wt
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

theorem inner_swap (n : ℕ) (a b : Seq) : inner n a b = inner n b a := by
  unfold inner
  apply sum_congr rfl
  intro k _
  ring

theorem inner_pos (h : ∃ k, k ≤ n ∧ a k ≠ 0) : 0 < inner n a a := by
  obtain ⟨k,hk,ne⟩ := h
  apply sum_pos'
  · intro i _
    rw [mul_assoc]
    exact mul_nonneg (wt_pos _ _).le (mul_self_nonneg _)
  · exact ⟨k,mem_range.mpr (by omega),by
      rw [mul_assoc]
      exact mul_pos (wt_pos _ _) (mul_self_pos.mpr ne)⟩

open Polynomial in
theorem coeff_eq (h : ∀ x y, poly n a x y = poly n b x y)
    (k : ℕ) (hk : k ≤ n) : a k = b k := by
  have p : (∑ i ∈ range (n+1), C (a i) * X^i : ℚ[X]) =
      ∑ i ∈ range (n+1), C (b i) * X^i := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,poly,one_pow,mul_one] using h x 1
  have e := congrArg (fun q : ℚ[X] => q.coeff k) p
  simpa only [finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq',sum_ite_eq,mem_range,
    ite_eq_left (show k<n+1 by omega)] using e

theorem mono (i j : ℕ) (r : ℚ) (e : i+j=n) (x y : ℚ) :
    poly n (fun k => if k=i then r else 0) x y = r*(x^i*y^j) := by
  simp only [poly,ite_mul,zero_mul,sum_ite_eq',mem_range,ite_eq_left (show i<n+1 by omega),
    show n-i=j by omega]

theorem repr {f : BrownThree.Q3} (hf : BrownThree.H n f) :
    ∃ a : Seq, ∀ x y, poly n a x y = f x y 0 := by
  induction hf with
  | zero => exact ⟨fun _ => 0,by simp [poly]⟩
  | add _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    refine ⟨fun k => a k+b k,fun x y => ?_⟩
    simp only [poly,add_mul,sum_add_distrib] at *
    rw [ha,hb]
  | atom i j k t h =>
    cases k with
    | zero => exact ⟨_,fun x y => by simpa using mono i j t h x y⟩
    | succ k => exact ⟨fun _ => 0,by simp [poly]⟩

def power (n : ℕ) (x y : ℚ) : Seq := fun k => n.choose k * (x^k * y^(n-k))

theorem power_eq (n : ℕ) (x y u v : ℚ) :
    poly n (power n x y) u v = (x*u+y*v)^n := by
  rw [poly,add_pow]
  apply sum_congr rfl
  intro i _
  simp only [power,mul_pow]
  ring

theorem reproduce (n : ℕ) (x y : ℚ) (a : Seq) :
    inner n (power n x y) a = n.factorial * poly n a x y := by
  rw [inner,poly,mul_sum]
  apply sum_congr rfl
  intro k hk
  have e : wt n k * n.choose k = (n.factorial : ℚ) := by
    unfold wt
    rw [mul_comm]
    exact_mod_cast (by rw [← mul_assoc,Nat.choose_mul_factorial_mul_factorial
      (show k ≤ n from Nat.le_of_lt_succ (mem_range.mp hk))] :
      n.choose k * (k.factorial * (n-k).factorial) = n.factorial)
  rw [power,← mul_assoc,e]
  ring

open BrownThree in
theorem subst_rows (n : ℕ) (p q r s : ℚ) :
    ∃ T : ℕ → Seq, ∀ i, i ≤ n → ∀ x y,
      poly n (T i) x y = (p*x+q*y)^i * (r*x+s*y)^(n-i) := by
  have t (i : ℕ) : ∃ t : Seq, i ≤ n → ∀ x y,
      poly n t x y = (p*x+q*y)^i * (r*x+s*y)^(n-i) := by
    by_cases h : i ≤ n
    · have f := (((H.xx.scale p).add (H.yy.scale q)).pow i).mul
        (((H.xx.scale r).add (H.yy.scale s)).pow (n-i))
      rw [Nat.add_sub_of_le h] at f
      obtain ⟨t,ht⟩ := repr f
      exact ⟨t,fun _ => ht⟩
    exact ⟨fun _ => 0,fun h' => (h h').elim⟩
  exact Classical.axiomOfChoice t

theorem adjoint (p q r s : ℚ)
    (ha : ∀ x y, poly n c x y = poly n a (p*x+q*y) (r*x+s*y))
    (hb : ∀ x y, poly n d x y = poly n b (p*x+r*y) (q*x+s*y)) :
    inner n c b = inner n a d := by
  obtain ⟨T,hT⟩ := subst_rows n p q r s
  let act (f : Seq) (j : ℕ) := ∑ i ∈ range (n+1), f i * T i j
  have sub (f : Seq) (x y : ℚ) :
      poly n (act f) x y = poly n f (p*x+q*y) (r*x+s*y) := by
    simp only [poly,act,sum_mul,mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sum,← hT i (Nat.le_of_lt_succ (mem_range.mp hi))]
    rfl
  have tr (f g : Seq) (he : ∀ x y, poly n g x y = poly n f (p*x+q*y) (r*x+s*y)) :
      inner n g b = ∑ i ∈ range (n+1), f i * inner n (T i) b := by
    have eq := coeff_eq (fun x y => (he x y).trans (sub f x y).symm)
    unfold inner
    rw [sum_congr rfl (fun i (hi : i ∈ range (n+1)) =>
      congrArg (fun z => wt n i * z * b i) (eq i (Nat.le_of_lt_succ (mem_range.mp hi))))]
    simp only [act,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  let u (i : ℕ) := (n.choose i : ℚ) * inner n (T i) b
  let v (i : ℕ) := (n.factorial : ℚ) * d i
  have eq (x y : ℚ) : poly n u x y = poly n v x y := by
    have e := tr (power n x y) (power n (p*x+r*y) (q*x+s*y)) (by
      intro i j
      rw [power_eq,power_eq]
      ring)
    rw [reproduce,← hb] at e
    unfold poly u v
    unfold poly power at e
    rw [mul_sum] at e
    simp only [mul_assoc,mul_comm,mul_left_comm] at e ⊢
    exact e.symm
  rw [tr _ _ ha,inner]
  apply sum_congr rfl
  intro i hi
  have ih := Nat.le_of_lt_succ (mem_range.mp hi)
  have e := coeff_eq eq i ih
  unfold u v at e
  have h : (n.choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ih).ne'
  have w : (n.choose i : ℚ) * wt n i = n.factorial := by
    unfold wt
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ih
  apply mul_left_cancel₀ h
  rw [← w] at e
  linear_combination a i * e

#print axioms TasakaFour.SliceForm.adjoint

end
end TasakaFour.SliceForm
