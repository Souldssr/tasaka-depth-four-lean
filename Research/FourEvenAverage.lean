import FourEvenExtension

/-!
# The sign average of the unprojected depth-four action

For even total degree, the simultaneous sign reversal acts trivially.
Fix the last sign and average over the eight other choices.
-/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

def insert (i : ℕ) (f : Tri) : Form := fun x y z w =>
  powE i x * f y z w + powE i (x-y) * (f x z w - f y z w) +
    powE i (y-z) * (f x y w - f x z w) + powE i (z-w) * (f x y z - f x y w)

def mean (f : Form) : Form := fun x y z w =>
  (f x y z w + f (-x) y z w + f x (-y) z w + f (-x) (-y) z w +
    f x y (-z) w + f (-x) y (-z) w + f x (-y) (-z) w + f (-x) (-y) (-z) w)/8

theorem negative (i : ℕ) {f : Tri} (h : NegAll f) (x y z w : ℂ) :
    insert i f (-x) (-y) (-z) (-w) = insert i f x y z w := by
  have e (u v : ℂ) : powE i (-u - -v) = powE i (u-v) := by
    rw [show -u - -v = -(u-v) by ring,powE_neg]
  unfold NegAll at h
  simp only [insert,powE_neg,h,e]

set_option maxHeartbeats 1000000 in
theorem mean_step (i : ℕ) {f : Tri} (h : NegAll f) (x y z w : ℂ) :
    mean (insert i f) x y z w =
      fullStep i (fun a b c => evenSum f a b c / 4) x y z w := by
  have flip (a b c : ℂ) : f a b (-c) = f (-a) (-b) c := by
    simpa only [neg_neg] using h (-a) (-b) c
  have e (a b : ℂ) : powE i (-a - b) = powE i (a+b) := by
    rw [show -a-b = -(a+b) by ring,powE_neg]
  have p (a b : ℂ) : powE i (-a + b) = powE i (a-b) := by
    rw [show -a+b = -(a-b) by ring,powE_neg]
  simp only [mean,insert,fullStep,evenSum,evenShift,flip,neg_neg,e,p,powE_neg,sub_neg_eq_add]
  ring

theorem mean_total {α : Type} (s : Finset α) (f : α → Form) (x y z w : ℂ) :
    mean (fun a b c d => ∑ i ∈ s, f i a b c d) x y z w =
    ∑ i ∈ s, mean (f i) x y z w := by
  simp only [mean,← sum_add_distrib,Finset.sum_div]

def original (r : Rows n) : Form := fun x y z w =>
  ∑ i : Head n, insert i.val (full _ (sectionAt r i)) x y z w

theorem original_neg (r : Rows n) (x y z w : ℂ) :
    original r (-x) (-y) (-z) (-w) = original r x y z w := by
  apply sum_congr rfl
  intro i _
  exact negative _ (triple_full _).neg _ _ _ _

theorem mean_original (r : Rows n) (x y z w : ℂ) :
    mean (original r) x y z w = ∑ i : Head n,
      fullStep i.val (fun a b c => evenSum (full _ (sectionAt r i)) a b c / 4) x y z w := by
  unfold original
  rw [mean_total (f:=fun i : Head n => insert i.val (full _ (sectionAt r i)))]
  apply sum_congr rfl
  intro i _
  exact mean_step _ (triple_full _).neg _ _ _ _

#print axioms TasakaFour.EvenRows.mean_original
end
end TasakaFour.EvenRows
