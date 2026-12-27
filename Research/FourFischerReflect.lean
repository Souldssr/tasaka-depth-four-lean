import FourFischerTilt

/-! # Reflection about the middle coefficient -/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

variable {n s : ℕ} {a b : Seq}

def rev (n : ℕ) (a : Seq) : Seq := fun k => a (n-k)
def project (σ : ℚ) (n : ℕ) (a : Seq) : Seq := fun k => (a k + σ*a (n-k))/2

theorem reflect_wt (h : s ≤ n) : wt n (n-s) = wt n s := by
  rw [wt,wt,show n-(n-s)=s by omega,mul_comm]

theorem reflected (n : ℕ) (a b : Seq) :
    inner n (rev n a) b = inner n a (rev n b) := by
  unfold inner rev
  rw [← sum_range_reflect _ (n+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-1-i=n-i by omega,reflect_wt (by omega),show n-(n-i)=i by omega]

variable {σ : ℚ}

theorem project_pair (hs : σ^2=1) (n : ℕ) (a b : Seq) :
    inner n (project σ n a) (project σ n b) = inner n (project σ n a) b := by
  have e : inner n (rev n (project σ n a)) b = σ * inner n (project σ n a) b := by
    rw [inner,inner,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp only [rev,project,show n-(n-i)=i by omega]
    linear_combination -wt n i * a (n-i) * b i / 2 * hs
  rw [reflected] at e
  have f : 2 * inner n (project σ n a) (project σ n b) =
      inner n (project σ n a) b + σ * inner n (project σ n a) (rev n b) := by
    unfold inner
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold project rev
    ring
  linear_combination (f + σ*e + inner n (project σ n a) b * hs) / 2

theorem project_norm (hs : σ^2=1) (n : ℕ) (a : Seq) :
    2 * inner n (project σ n a) (project σ n a) = inner n a a + σ * inner n a (rev n a) := by
  rw [project_pair hs,← reflected]
  unfold inner
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold project rev
  ring

private theorem cross (x y : ℚ) (i : ℕ) (hi : i≤n) (h : n=2*s) :
    2 * 3^s * x * y ≤ 3^(n-i) * x^2 + 3^i * y^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<3^(n-i) by positivity)
  have e : (3:ℚ)^(n-i) * 3^i = (3^s)^2 := by rw [← pow_add,← pow_mul,show n-i+i=s*2 by omega]
  rw [mul_add,← mul_assoc _ _ (y^2),e]
  nlinarith only [sq_nonneg ((3:ℚ)^(n-i)*x - 3^s*y)]

theorem reflected_bound (hs : σ^2=1) (a : Seq) (h : n=2*s) :
    3^s * (-(σ * inner n a (rev n a))) ≤ norm n a := by
  let f (i : ℕ) := wt n i * a i * (3^(n-i)*a i)
  have e' : (∑ i ∈ range (n+1), f (n-i)) = ∑ i ∈ range (n+1), f i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (n+1)
  change 3^s * (-(σ * inner n a (rev n a))) ≤ ∑ i ∈ range (n+1), f i
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<2 by norm_num)
  rw [two_mul (∑ i ∈ range (n+1), f i)]
  conv_rhs => rhs; rw [← e']
  rw [← sum_add_distrib,inner,mul_sum,← sum_neg_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have t := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold f rev
  rw [reflect_wt t,show n-(n-i)=i by omega]
  have u := mul_le_mul_of_nonneg_left (cross (-σ*a i) (a (n-i)) i t h) (wt_pos n i).le
  rw [mul_pow,neg_sq,hs,one_mul] at u
  linear_combination u

theorem project_lower (hs : σ^2=1) (h : n=2*s) (ht : 2*norm n a ≤ 3^s * inner n a a) :
    inner n a a ≤ 4 * inner n (project σ n a) (project σ n a) := by
  have e : 2 * (-(σ * inner n a (rev n a))) ≤ inner n a a := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<3^s by positivity)
    linarith only [reflected_bound hs a h,ht]
  linarith only [project_norm hs n a,e]

#print axioms TasakaFour.SliceForm.project_lower

end
end TasakaFour.SliceForm
