import FourFaceSpread
import FourThird

/-!
# The first nonzero slice of the second face

On the last face H take the difference W between H and the second
face U. Each W slice is a binary right null vector. Vanishing of
the low U slices then forces vanishing of the same W slices via
the shifted reflection of a binary null vector.
-/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset
variable {n A l : ℕ} {q : Tensor}

def part (q : Tensor) (A i : ℕ) : Slice := fun j k => q i (A+1) j k
def rest (q : Tensor) (A i : ℕ) : Slice := fun j k => q i j k (A+1) - part q A i j k
def Low (q : Tensor) (A l : ℕ) : Prop := ∀ a b c, a<l → part q A a b c = 0

theorem adjacent_ne (i : ℕ) : bin (i+1) i ≠ 0 := by have := bin_next_gt i; linarith

variable (p : FaceConditions n A q)
include p

theorem scale_swap (a b c : ℕ) :
    bin (a+1) a * part q A a (b+1) c = bin (b+1) b * part q A b (a+1) c := by
  unfold part
  rw [← p.front,← p.front,p.symmetric]

theorem part_sym (a b c : ℕ) : part q A a b c = part q A a c b := p.snd a b c

theorem part_zero (h : Low q A l) (a b c : ℕ) (lt : b ≤ l) : part q A a b c = 0 := by
  cases b with
  | zero => rw [part,p.back]; simp [jump]
  | succ b =>
    have z := p.scale_swap a b c
    rw [h b (a+1) c (by omega),mul_zero] at z
    exact (mul_eq_zero.mp z).resolve_left (adjacent_ne _)

theorem rest_kernel (a i j : ℕ) : two (rest q A a) i j = 0 := by
  have u := two_eq (part q A a) i j
  rw [pair_sym (fun i j _ => p.part_sym a i j),add_zero] at u
  have v : two (rest q A a) i j =
      two (fun x y => q a x y (A+1)) i j - two (part q A a) i j := by
    unfold rest two
    rw [jump_sub]
    ring
  rw [v,u,p.overlap,part,sub_self]

theorem low_third (h : Low q A l) (i j k : ℕ) (lt : k ≤ l) :
    q i j k (A+1) = q j i k (A+1) := by
  apply jump_detect (fun a b => q a b k (A+1)) (i+j) _ i j rfl
  intro a b _
  have z := p.part_zero h b k a lt
  rw [p.part_sym,part,p.back,neg_eq_zero] at z
  exact z

theorem low_first (h : Low q A l) (i j k : ℕ) (lt : i < l) :
    q i j k (A+1) = q j i k (A+1) := by
  have aux (a b : ℕ) (ha : a<l) (hab : a<b) :
      q a b k (A+1) = q b a k (A+1) := by
    apply jump_short (fun x y => q x y k (A+1)) (a+b-1) l _ a b (by omega) ha hab
    intro x y _ hx
    have z := p.part_zero h y (x+1) k (by omega)
    rw [part,p.back,neg_eq_zero] at z
    exact z
  rcases lt_trichotomy i j with t|rfl|t
  · exact aux i j lt t
  · rfl
  · exact (aux j i (by omega) t).symm

theorem low_rest (h : Low q A l) (i j k : ℕ) (lt : i < l) :
    rest q A j i k = rest q A i j k := by
  rw [rest,rest,p.low_first h i j k lt,h i j k lt,p.part_zero h j i k (by omega)]

theorem vanish_rest (h : Low q A l) :
    ∀ i j k, i<l → rest q A i j k = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j k lt
    have step (x y : ℕ) : q x y (i+1) (A+1) = bin (i+1) i * rest q A i x (y+1) := by
      have lo (a b : ℕ) (v : a < i) : rest q A x a b = 0 := by
        rw [p.low_rest h a x b (by omega),ih a v x b (by omega)]
      have z := two_lead (p.rest_kernel x) lo y
      rw [p.low_rest h i x _ lt] at z
      rw [show q x y (i+1) (A+1) = rest q A x y (i+1) by
        rw [rest,p.part_sym x y,p.part_zero h _ _ _ (by omega),sub_zero],z]
    refine two_reflection (p.rest_kernel i) ?_ j k
    intro x y
    apply mul_left_cancel₀ (adjacent_ne i)
    rw [← step,← step,p.low_third h x y _ (by omega)]

theorem vanish_last (h : Low q A l) (i j k : ℕ) (lt : i < l) :
    q i j k (A+1) = 0 := by
  have v := p.vanish_rest h i j k lt
  rwa [rest,h i j k lt,sub_zero] at v

end
#print axioms TasakaFour.Column.FaceConditions.rest_kernel
#print axioms TasakaFour.Column.FaceConditions.vanish_rest
#print axioms TasakaFour.Column.FaceConditions.vanish_last
end TasakaFour.Column.FaceConditions
