import BrownBinomial

namespace BrownThree
noncomputable section
open Finset

def biEven (b : Bi) : Bi := fun x y => (b x y + b (-x) y)/2

def evenInsert (i : ℕ) (b : Bi) : Tri := fun x y z =>
  powE i x * b y z + evenShift i x y * (b x z - b y z) +
    evenShift i y z * (b x y - b x z)

def reduced (i : ℕ) (b : Bi) : Tri := trim (evenInsert i b)

private theorem even_insert (i : ℕ) {b : Bi} (hb : Double b) (x y z : ℂ) :
    evenSum (insertOne i b) x y z = 4 * evenInsert i (biEven b) x y z := by
  have flip (u v : ℂ) : b u (-v) = b (-u) v := by
    simpa only [neg_neg] using hb.neg (-u) v
  have h1 (u v : ℂ) : powE i (-u + v) = powE i (u-v) := by
    rw [show -u + v = -(u-v) by ring,powE_neg]
  have h2 (u v : ℂ) : powE i (-u-v) = powE i (u+v) := by
    rw [show -u-v = -(u+v) by ring, powE_neg]
  simp only [evenSum,insertOne,evenInsert,biEven,evenShift,powE_neg,h1,h2,sub_neg_eq_add,
    hb.neg,flip]
  ring

private theorem reduced_missing (i : ℕ) (a b : ℂ → ℂ) (c : ℂ) (x y z : ℂ) :
    reduced i (fun u v => a u + b v - c) x y z = 0 := by
  unfold reduced trim evenInsert
  ring

theorem reduced_add (i : ℕ) (a b : Bi) (x y z : ℂ) :
    reduced i (fun u v => a u v + b u v) x y z = reduced i a x y z + reduced i b x y z := by
  unfold reduced trim evenInsert
  ring

theorem reduced_scale (i : ℕ) (r : ℂ) (a : Bi) (x y z : ℂ) :
    reduced i (fun u v => r * a u v) x y z = r * reduced i a x y z := by
  unfold reduced trim evenInsert
  ring

theorem reduced_sum {α : Type} (s : Finset α) (i : ℕ)
    (r : α → ℂ) (a : α → Bi) (x y z : ℂ) :
    reduced i (fun u v => ∑ t ∈ s, r t * a t u v) x y z =
      ∑ t ∈ s, r t * reduced i (a t) x y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduced,trim,evenInsert]
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    rw [reduced_add, reduced_scale, ih]

theorem pos_insert (i : ℕ) {b : Bi} (hb : Double b) (x y z : ℂ) :
    pos3 (insertOne i b) x y z = reduced i (pos2 b) x y z := by
  have eq : biEven b = fun u v => pos2 b u v + (b u 0 + b 0 v - b 0 0) := by
    funext u v
    unfold biEven pos2
    ring
  calc
    _ = reduced i (biEven b) x y z := by
      simp only [pos3,reduced,trim,even_insert i hb]
      ring
    _ = _ := by
      rw [eq,reduced_add,reduced_missing i (fun u => b u 0) (b 0) (b 0 0),add_zero]

def mon2 (j k : ℕ) : Bi := fun u v => powE j u * powE k v

theorem reduced_mono (i j k : ℕ) (x y z : ℂ) :
    reduced i (mon2 j k) x y z =
      powE i x * (powE j y * powE k z) +
      correction i j x y * powE k z + powE j x * correction i k y z := by
  have a (u : ℂ) : evenShift i 0 u = powE i u := by
    simp only [evenShift,zero_add,zero_sub,powE_neg]
    ring
  have b (u : ℂ) : evenShift i u 0 = powE i u := by
    simp only [evenShift, add_zero, sub_zero]
    ring
  simp only [reduced,trim,evenInsert,mon2,correction,powE_zero,a,b]
  ring

end
end BrownThree
