import BrownIndex

/-!
# Even orders of falling factorials on a fixed diagonal

Let (xᵢ,yᵢ) be pairs with common sum C and distinct products. Differences
of falling factorials of orders 2,4,...,2r distinguish the r pairs
provided xᵢ ≠ yᵢ and C is sufficiently large. We reduce this assertion
to interpolation in the products xᵢ yᵢ.
-/
namespace TasakaFour.Moments
noncomputable section
open Finset

variable {ι : Type*}

private theorem interpolate (s : Finset ι) (t w : ι → ℚ)
    (ht : Set.InjOn t s)
    (hm : ∀ j < s.card, ∑ i ∈ s, w i * t i ^ j = 0) :
    ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    have hz (j) (hj : j < s.card + 1) :
        ∑ i ∈ insert a s, w i * t i ^ j = 0 :=
      hm j (by rwa [card_insert_of_notMem ha])
    have hh (j) (hj : j < s.card) :
        ∑ i ∈ s, (w i * (t i - t a)) * t i ^ j = 0 := by
      calc
        _ = ∑ i ∈ insert a s, (w i * (t i - t a)) * t i ^ j := by
          rw [sum_insert ha]; simp
        _ = (∑ i ∈ insert a s, w i * t i ^ (j+1)) -
            t a * (∑ i ∈ insert a s, w i * t i ^ j) := by
          rw [mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          rw [pow_succ]; ring
        _ = 0 := by rw [hz (j+1) (by omega),hz j (by omega)]; ring
    have hw : ∀ i ∈ s, w i = 0 := by
      intro i hi
      have hne : t i - t a ≠ 0 := sub_ne_zero.mpr fun e =>
        ha ((ht (mem_insert_of_mem hi) (mem_insert_self _ _) e) ▸ hi)
      exact (mul_eq_zero.mp (ih (fun i => w i * (t i - t a)) (fun _ hi _ hj =>
        ht (mem_insert_of_mem hi) (mem_insert_of_mem hj)) hh i hi)).resolve_right hne
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · have h := hz 0 (by omega)
      rw [sum_insert ha, sum_eq_zero (fun i hi => by rw [hw i hi,zero_mul])] at h
      simpa using h
    · exact hw i hi

def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (x-k) * fall x k

theorem fall_nat (x k : ℕ) : fall (x:ℚ) k = (x.descFactorial k : ℚ) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases e : k ≤ x
    · rw [Nat.cast_sub e]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x < k)]
      simp

def moment (s : Finset ι) (x y w : ι → ℚ) (k j : ℕ) : ℚ :=
  ∑ i ∈ s, w i * (fall (x i) k - fall (y i) k) * (x i * y i) ^ j

section
variable {s : Finset ι} {x y : ι → ℚ} {C : ℚ} (h : ∀ i ∈ s, x i + y i = C)
include h

private theorem step (w : ι → ℚ) (k j : ℕ) :
    moment s x y w (k+2) j =
      (C - 2*k - 1) * moment s x y w (k+1) j -
      moment s x y w k (j+1) + k * (C-k) * moment s x y w k j := by
  simp only [moment,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← h i hi,pow_succ]
  simp only [fall,Nat.cast_add,Nat.cast_one]
  ring

private theorem leading (w : ι → ℚ) (k j : ℕ)
    (low : ∀ t < k+j, moment s x y w 1 t = 0) :
    moment s x y w (2*k+1) j = (-1:ℚ)^k * moment s x y w 1 (k+j) ∧
    moment s x y w (2*k+2) j =
      (-1:ℚ)^k * (k+1) * (C-2*k-1) * moment s x y w 1 (k+j) := by
  induction k generalizing j with
  | zero =>
    have z (l) : moment s x y w 0 l = 0 := by simp [moment,fall]
    simp only [Nat.mul_zero,Nat.zero_add,pow_zero,one_mul,Nat.cast_zero]
    rw [step h w 0 j,z,z]
    ring_nf
    simp
  | succ k ih =>
    have e := ih j (fun t ht => low t (by omega))
    rw [low (k+j) (by omega)] at e
    have f := ih (j+1) (fun t ht => low t (by omega))
    have odd : moment s x y w (2*(k+1)+1) j =
        (-1:ℚ)^(k+1) * moment s x y w 1 (k+1+j) := by
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,step h,e.2,e.1,f.1,
        show k+(j+1)=k+1+j by omega,pow_succ]
      ring
    refine ⟨odd,?_⟩
    rw [show 2*(k+1)+2=(2*k+2)+2 by omega, step h,
      show 2*k+2+1 = 2*(k+1)+1 by omega,odd,e.2,f.2,show k+(j+1)=k+1+j by omega]
    push_cast
    rw [pow_succ]
    ring

theorem separate (w : ι → ℚ)
    (hne : ∀ i ∈ s, x i ≠ y i)
    (ht : Set.InjOn (fun i => x i * y i) s)
    (bound : ∀ k < s.card, 2 * (k : ℚ) + 1 < C)
    (hm : ∀ k < s.card, moment s x y w (2*k+2) 0 = 0) :
    ∀ i ∈ s, w i = 0 := by
  have hz (k) (hk : k < s.card) : moment s x y w 1 k = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have e := (leading h w k 0 fun t ht => ih t ht (by omega)).2
      rw [hm k hk, Nat.add_zero] at e
      have hp : C - 2*k - 1 ≠ 0 := ne_of_gt (by linarith [bound k hk])
      have hn : (-1:ℚ)^k * (k+1) * (C-2*k-1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) hp
      exact (mul_eq_zero.mp e.symm).resolve_left hn
  have he (i) (hi : i ∈ s) :=
    interpolate s _ (fun u => w u * (fall (x u) 1 - fall (y u) 1)) ht hz i hi
  intro i hi
  apply (mul_eq_zero.mp (he i hi)).resolve_right
  simpa [fall] using sub_ne_zero.mpr (hne i hi)

end
#print axioms TasakaFour.Moments.separate
end
end TasakaFour.Moments
