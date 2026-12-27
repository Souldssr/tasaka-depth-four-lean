import FourReduction

/-!
# Insertion after positive even projection

In the reduced formula the free term is on the right. The kernel
that multiplies each difference then vanishes on both axes.
-/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

def mixed (i : ℕ) : Bi :=
  fun x y => evenShift i x y - powE i x - powE i y

theorem mixed_flip (i : ℕ) (x y : ℂ) : mixed i x y = mixed i y x := by
  unfold mixed evenShift
  rw [add_comm x y,powE_swap i x y]
  ring

theorem mixed_left (i : ℕ) (x : ℂ) : mixed i 0 x = 0 := by
  simp only [mixed,evenShift,powE_zero,zero_add,zero_sub,powE_neg]
  ring

theorem mixed_right (i : ℕ) (x : ℂ) : mixed i x 0 = 0 := by
  rw [mixed_flip,mixed_left]

def pairStep (i : ℕ) (f : ℂ → ℂ) : Bi := fun x y =>
  f x * powE i y + mixed i x y * (f x - f y)

def threeStep (i : ℕ) (f : Bi) : Tri := fun x y z =>
  f x y * powE i z + mixed i x y * (f x z - f y z) +
    mixed i y z * (f x y - f x z)

def fourStep (i : ℕ) (f : Tri) : Form := fun x y z w =>
  f x y z * powE i w + mixed i x y * (f x z w - f y z w) +
    mixed i y z * (f x y w - f x z w) + mixed i z w * (f x y z - f x y w)

theorem pair_step (i j : ℕ) : pos2 (two i j) = pairStep i (powE j) := by
  funext x y
  rw [pos2_two]
  unfold pairStep mixed correction
  ring

theorem three_step {f : Bi} (i : ℕ) (a : ∀ t, f 0 t = 0) (b : ∀ t, f t 0 = 0) :
    reduced i f = threeStep i f := by
  funext x y z
  have l (t : ℂ) : evenShift i 0 t = powE i t := by
    simp only [evenShift,zero_add,zero_sub,powE_neg]
    ring
  have r (t : ℂ) : evenShift i t 0 = powE i t := by
    simp only [evenShift,add_zero,sub_zero]
    ring
  simp only [reduced,trim,evenInsert,threeStep,mixed,a,b,l,r,powE_zero]
  ring

theorem three_row (i j k : ℕ) :
    pos3 (three i j k) = threeStep i (pairStep j (powE k)) := by
  funext x y z
  rw [three,pos_insert i (double_two j k),pair_step,three_step]
  · intro t
    simp [pairStep,powE_zero,mixed_left]
  · intro t
    simp [pairStep,powE_zero,mixed_right]

def mono (u : Quad n) : Form := fun x y z w =>
  powE u.a x * (powE u.b y * (powE u.c z * powE u.d w))

theorem step_mono (a b c d : ℕ) (x y z w : ℂ) :
    fourStep a (fun s t u => powE b s * (powE c t * powE d u)) x y z w =
      powE a x * (powE b y * (powE c z * powE d w)) +
      correction a b x y * (powE c z * powE d w) +
      powE b x * (correction a c y z * powE d w) +
      powE b x * (powE c y * correction a d z w) := by
  unfold fourStep mixed correction
  ring

theorem four_sum {α : Type} (s : Finset α) (i : ℕ) (r : α → ℂ) (a : α → Tri)
    (x y z w : ℂ) :
    fourStep i (fun u v t => ∑ j ∈ s, r j * a j u v t) x y z w =
    ∑ j ∈ s, r j * fourStep i (a j) x y z w := by
  simp only [fourStep,← sum_sub_distrib,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

#print axioms TasakaFour.EvenRows.three_row
#print axioms TasakaFour.EvenRows.step_mono
end
end TasakaFour.EvenRows
