import FourBlockCertificate

/-!
# Omitting zero ranges of the witness

The first coordinate of the input has a lower cutoff L. Its support
after the first product is contained in a+b ≥ L. These exact support
bounds shorten the sums in the first two factors.
-/
namespace TasakaFour.Packed.Trim
open Finset

def fromIdx (f : ℕ → ℕ) (l k : ℕ) := sumUp (fun i => f (l+i)) (k-l)

theorem fromIdx_eq (f : ℕ → ℕ) (l k : ℕ) (z : ∀ i, i<l → f i = 0) :
    fromIdx f l k = sumUp f k := by
  rw [fromIdx,sumUp_range,sumUp_range]
  by_cases h : k ≤ l
  · simp only [Nat.sub_eq_zero_of_le h,range_zero,sum_empty]
    exact (sum_eq_zero fun i hi => z i (lt_of_lt_of_le (mem_range.mp hi) h)).symm
  have e := sum_range_add f l (k-l)
  have a : ∑ i ∈ range l, f i = 0 := sum_eq_zero fun _ hi => z _ (mem_range.mp hi)
  rw [show l+(k-l)=k by omega,a,zero_add] at e
  exact e.symm

def high (L : ℕ) (v : Table) : Table :=
  fun a b c => if a < L then 0 else v a b c

def prod (a b : ℕ) := if a = 0 then 0 else a*b

theorem prod_eq (a b : ℕ) : prod a b = a*b := by unfold prod; split <;> simp_all

def zval (L p : ℕ) (v : Table) (a b c d : ℕ) : ℕ :=
  if a+b < L then 0 else
    high L v a b c +
    fromIdx (fun i => prod (betaMod p a i (a+b-i)) (v i (a+b-i) c)) L (a+b+1) +
    if b < L then 0 else
      sumUp (fun i => prod (betaMod p a i (a+c-i)) (v b i (a+c-i))) (a+c+1) +
      sumUp (fun i => prod (betaMod p a i (a+d-i)) (v b c i)) (a+d+1)

theorem zval_eq (L p : ℕ) (v : Table) (a b c d : ℕ) :
    zval L p v a b c d = rowValue p (high L v) a b c d := by
  let f (i : ℕ) := betaMod p a i (a+b-i) * high L v i (a+b-i) c
  have first : fromIdx (fun i => prod (betaMod p a i (a+b-i)) (v i (a+b-i) c)) L (a+b+1) =
      sumUp f (a+b+1) := by
    rw [← fromIdx_eq f L _ (fun i lt => by simp [f,high,lt])]
    simp only [fromIdx,prod_eq,f,high,Nat.not_lt_of_ge (Nat.le_add_right L _),ite_false]
  rw [zval,first,rowValue]
  by_cases small : a+b < L
  · have la : a < L := by omega
    have lb : b < L := by omega
    have z : sumUp f (a+b+1) = 0 := by
      rw [sumUp_range]
      refine sum_eq_zero fun i hi => ?_
      have li := mem_range.mp hi
      simp [f,high,show i < L by omega]
    simp only [ite_eq_left small,show
      sumUp (fun i => betaMod p a i (a+b-i) * high L v i (a+b-i) c) (a+b+1) = 0 from z]
    simp [sumUp_range,high,la,lb]
  · rw [ite_eq_right small]
    unfold f
    by_cases lb : b < L
    · simp [sumUp_range,high,lb]
    · simp [prod_eq,high,lb,add_assoc]

def yval (L p : ℕ) (v : Table) (a b c d : ℕ) : ℕ :=
  v a b c +
    fromIdx (fun i => prod (betaMod p b i (b+c-i)) (v a i (b+c-i))) (L-a) (b+c+1) +
    if a+c < L then 0 else
      sumUp (fun i => prod (betaMod p b i (b+d-i)) (v a c i)) (b+d+1)

theorem yval_eq (L p : ℕ) (v : Table) (hv : ∀ i j k, i+j < L → v i j k = 0)
    (a b c d : ℕ) : yval L p v a b c d = valueY p v a b c d := by
  simp only [yval,prod_eq,valueY]
  rw [fromIdx_eq _ (L-a) _ (by intro i hi; rw [hv a i _ (by omega),mul_zero])]
  split
  next h => simp [sumUp_range,hv a c _ h]
  next => rfl

def xval (p : ℕ) (v : Table) (a b c d : ℕ) : ℕ :=
  v a b c + sumUp (fun i => prod (betaMod p c i (c+d-i)) (v a b i)) (c+d+1)

theorem xval_eq (p : ℕ) (v : Table) : xval p v = valueX p v := by
  funext a b c d
  simp only [xval,valueX,prod_eq]

def eval (L p n : ℕ) (v : Table) :=
  valueD p (via n (xval p (via n (yval L p (via n (zval L p (strict v)))))))

theorem eval_eq (L p n : ℕ) (v : Table) : eval L p n v = lieValue p n (high L v) := by
  have hs : ∀ i j k, i+j < L → via n (zval L p (strict v)) i j k = 0 := by
    intro i j k lt
    change zval L p _ i j k _ = 0
    rw [zval,ite_eq_left lt]
  have he : yval L p (via n (zval L p (strict v))) =
      valueY p (via n (zval L p (strict v))) := by
    funext a b c d
    exact yval_eq L p _ hs _ _ _ _
  have h : zval L p (strict v) = rowValue p (strict (high L v)) := by
    funext a b c d
    rw [zval_eq]
    rfl
  rw [eval,he,xval_eq,h,lieValue]

end TasakaFour.Packed.Trim
