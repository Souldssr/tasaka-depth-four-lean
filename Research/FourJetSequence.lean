import FourJetDiff

/-!
# The recurrence for a difference of one-variable values

Only the period equations enter here.  No assumption on the first
or the last nonzero letter of the underlying sequence is needed.
-/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u : ℕ → ℚ}

def translated (u : ℕ → ℚ) (k : ℕ) : Slice := fun i j =>
  ∑ r ∈ range (k+1), ((2*(k+1)).choose (2*r) : ℚ) * (u (i+r) - u (j+r))

def Compatible (s : ℕ) (u : ℕ → ℚ) : Prop :=
  ∀ i j k, i+j+k=s → wedge (translated u k) i j = 0

def sample (s : ℕ) (u : ℕ → ℚ) : Slice := fun i j =>
  if i+j=2*s+6 ∧ i%2=0 ∧ j%2=0 then u (i/2-1) else 0

theorem sample_even (s : ℕ) (u : ℕ → ℚ) : Even (sample s u) := by
  intro i j h
  rw [sample,ite_eq_right (by omega)]

theorem sample_on (u : ℕ → ℚ) (i j : ℕ) (h : i+j=s+1) :
    sample s u (2*(i+1)) (2*(j+1)) = u i := by
  rw [sample,ite_eq_left (by omega),show 2*(i+1)/2-1=i by omega]

theorem sample_diff (s : ℕ) (u : ℕ → ℚ) (k i j : ℕ) :
    positive (anti (evenDiff (sample s u) (k+1))) i j =
      if i+j+k=s then 2 * translated u k i j else 0 := by
  rw [positive,anti,Pi.sub_apply,Pi.sub_apply,flip,diff_succ,diff_succ,← mul_sub,← sum_sub_distrib]
  split
  next h =>
    rw [translated]
    congr 1
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    rw [sample,sample,ite_eq_left (by omega),ite_eq_left (by omega),
      show (2*(i+1)+2*t)/2-1=i+t by omega,show (2*(j+1)+2*t)/2-1=j+t by omega]
    ring
  next h =>
    refine mul_eq_zero_of_right _ ?_
    apply sum_eq_zero
    intro t ht
    have := mem_range.mp ht
    rw [sample,sample,ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

theorem wedge_agree (x y : ℕ) (c : ℚ)
    (h : ∀ i j, i+j=x+y → f i j = c * g i j) :
    wedge f x y = c * wedge g x y := by
  have w (a b : ℕ) (t : a+b=x+y) : lowerSum f a b = c * lowerSum g a b := by
    rw [lowerSum,lowerSum,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [h _ _ (by omega)]
    ring
  rw [wedge,wedge,h _ _ rfl,w x y rfl,w y x (by omega)]
  ring

theorem Compatible.pure (p : Compatible s u) : Pure (sample s u) := by
  apply pure_of_even (diff_even (sample_even _ _))
  intro n i j
  cases n with
  | zero => simp [diff_zero,wedge,lowerSum,positive,anti,flip]
  | succ k =>
    by_cases e : i+j+k=s
    · rw [wedge_agree (g:=translated u k) i j 2 (fun a b h => by
        rw [sample_diff,ite_eq_left (by omega)]),p i j k e,mul_zero]
    rw [wedge_agree (g:=translated u k) i j 0 (fun a b h => by
      rw [sample_diff,ite_eq_right (by omega),zero_mul]),zero_mul]

theorem Compatible.recurrence (p : Compatible s u) (i j : ℕ) (ij : i+j+3=s) :
    4 * (u (i+1)-u (j+3)) - 17 * (u (i+2)-u (j+2)) +
    4 * (u (i+3)-u (j+1)) = 0 := by
  have e := p.pure.rec (2*i+1) (2*j+1)
  have t (i j : ℕ) (h : i+j=s+1) :
      anti (sample s u) (2*(i+1)) (2*(j+1)) = u i - u j := by
    rw [anti,Pi.sub_apply,Pi.sub_apply,flip,sample_on u _ _ h,sample_on u _ _ (by omega)]
  rw [show 2*i+1+3=2*(i+1+1) by omega,show 2*i+1+5=2*(i+2+1) by omega,
    show 2*i+1+7=2*(i+3+1) by omega,show 2*j+1+3=2*(j+1+1) by omega,
    show 2*j+1+5=2*(j+2+1) by omega,show 2*j+1+7=2*(j+3+1) by omega,
    t _ _ (by omega),t _ _ (by omega),t _ _ (by omega)] at e
  exact e

#print axioms TasakaFour.Column.Jet.Compatible.pure
#print axioms TasakaFour.Column.Jet.Compatible.recurrence
end
end TasakaFour.Column.Jet
