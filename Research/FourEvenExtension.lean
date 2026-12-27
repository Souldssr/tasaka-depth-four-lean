import FourEvenInsertion

/-!
# Extending positive even rows to the zero exponents

The extension uses only evaluations at repeated arguments. It does
not assume the shuffle identities or membership in a Lie subspace.
-/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

def extendTwo (f : Bi) : Bi := fun x y => f x y + f x x - f y y

def extendThree (f : Tri) : Tri := fun x y z =>
  extendTwo (fun s t => f s t z) x y +
  extendTwo (fun s t => f s t x) x z - extendTwo (fun s t => f s t y) y z +
  extendTwo (fun s t => f s t y) x y - extendTwo (fun s t => f s t z) x z

def extendFour (f : Form) : Form := fun x y z w =>
  extendThree (fun r s t => f r s t w) x y z +
  extendThree (fun r s t => f r s t x) x z w - extendThree (fun r s t => f r s t y) y z w +
  extendThree (fun r s t => f r s t y) x y w - extendThree (fun r s t => f r s t z) x z w +
  extendThree (fun r s t => f r s t z) x y z - extendThree (fun r s t => f r s t w) x y w

def fullStep (i : ℕ) (f : Tri) : Form := fun x y z w =>
  powE i x * f y z w + evenShift i x y * (f x z w - f y z w) +
    evenShift i y z * (f x y w - f x z w) + evenShift i z w * (f x y z - f x y w)

theorem extend_pair (i j : ℕ) : extendTwo (pairStep i (powE j)) = biEven (two i j) := by
  funext x y
  have a : powE i (-x-y) = powE i (x+y) := by
    rw [show -x-y=-(x+y) by ring,powE_neg]
  simp only [extendTwo,pairStep,biEven,two,mixed,evenShift,powE_neg,a]
  ring

theorem extend_triple (i : ℕ) (f : Bi) :
    extendThree (threeStep i f) = evenInsert i (extendTwo f) := by
  funext x y z
  have b (u v : ℂ) : evenShift i u v = mixed i u v + powE i u + powE i v := by
    unfold mixed
    ring
  simp only [extendThree,extendTwo,threeStep,evenInsert,b,mixed_flip]
  ring

theorem average_triple (i j k : ℕ) (x y z : ℂ) :
    evenSum (three i j k) x y z =
    4 * evenInsert i (biEven (two j k)) x y z := by
  have flip (u v : ℂ) : two j k u (-v) = two j k (-u) v := by
    simpa only [neg_neg] using two_neg j k (-u) v
  have c (u v : ℂ) : powE i (-u + v) = powE i (u-v) := by
    rw [show -u + v = -(u-v) by ring,powE_neg]
  have d (u v : ℂ) : powE i (-u-v) = powE i (u+v) := by
    rw [show -u-v = -(u+v) by ring, powE_neg]
  simp only [three,evenSum,insertOne,evenInsert,biEven,evenShift,powE_neg,c,d,
    sub_neg_eq_add,flip,neg_neg]
  ring

theorem recover_triple (i j k : ℕ) (x y z : ℂ) :
    extendThree (pos3 (three i j k)) x y z = evenSum (three i j k) x y z / 4 := by
  rw [three_row,extend_triple,extend_pair,average_triple]
  ring

#print axioms TasakaFour.EvenRows.recover_triple
end
end TasakaFour.EvenRows
