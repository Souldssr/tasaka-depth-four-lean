import BrownDouble

/- Unshuffle the full space of iterated rows before applying the Lie lemma. -/
namespace BrownThree
noncomputable section

def split3 (f : Tri) : Tri := fun x y z => f x y z + f y x z + f y z x

def pos3 (f : Tri) : Tri := fun x y z => trim (evenSum f) x y z / 4

structure Triple (f : Tri) : Prop where
  polynomial : Poly3 f
  neg : NegAll f
  even : ∀ x y z, split3 f (-x) y z = split3 f x y z
  zero : ∀ y z, split3 f 0 y z = 0
  dbl : ∀ x, Double (split3 f x)
  compat : ∀ x y z, split3 (sharp f) x y z = split3 f x y (y+z)

variable {f g : Tri}

theorem Triple.add (hf : Triple f) (hg : Triple g) :
    Triple (fun x y z => f x y z + g x y z) := by
  have h (x y z : ℂ) : split3 (fun a b c => f a b c + g a b c) x y z =
      split3 f x y z + split3 g x y z := by unfold split3;ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    exact (hf.polynomial _ _ _ ha hb hc).add (hg.polynomial _ _ _ ha hb hc)
  · intro x y z
    dsimp only
    rw [hf.neg,hg.neg]
  · intro x y z
    rw [h,h,hf.even,hg.even]
  · intro y z
    rw [h,hf.zero,hg.zero,add_zero]
  · intro x
    rw [show split3 (fun a b c => f a b c + g a b c) x =
        (fun y z => split3 f x y z + split3 g x y z) from funext (fun y => funext (h x y))]
    exact (hf.dbl x).add (hg.dbl x)
  · intro x y z
    linear_combination (norm := (simp only [split3,sharp]; ring)) hf.compat x y z + hg.compat x y z

theorem Triple.scale (hf : Triple f) (t : ℂ) :
    Triple (fun x y z => t * f x y z) := by
  have h (x y z : ℂ) : split3 (fun a b c => t * f a b c) x y z =
      t * split3 f x y z := by unfold split3;ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    exact (Poly.cn t).mul (hf.polynomial _ _ _ ha hb hc)
  · intro x y z
    dsimp only
    rw [hf.neg]
  · intro x y z
    rw [h,h,hf.even]
  · intro y z
    rw [h,hf.zero,mul_zero]
  · intro x
    rw [show split3 (fun a b c => t * f a b c) x =
        (fun y z => t * split3 f x y z) from funext (fun y => funext (h x y))]
    exact (hf.dbl x).scale t
  · intro x y z
    linear_combination (norm := (simp only [split3,sharp]; ring)) t * hf.compat x y z

theorem two_neg (i j : ℕ) (x y : ℂ) : two i j (-x) (-y) = two i j x y :=
  (double_two i j).neg x y

def insertOne (i : ℕ) (b : Bi) : Tri := fun x y z =>
  powE i x * b y z + powE i (x-y) * (b x z - b y z) + powE i (y-z) * (b x y - b x z)

def three (i j k : ℕ) : Tri := insertOne i (two j k)

theorem split_three (i j k : ℕ) (x y z : ℂ) :
    split3 (three i j k) x y z =
    powE i x * two j k y z + powE j x * two i k y z + powE k x * two i j y z := by
  unfold split3 three insertOne two
  rw [powE_swap i x y,powE_swap i x z,powE_swap j x y,powE_swap j x z]
  ring

set_option maxHeartbeats 1500000 in
theorem split_sharp (i j k : ℕ) (x y z : ℂ) :
    split3 (sharp (three i j k)) x y z = split3 (three i j k) x y (y+z) := by
  rw [split_three]
  unfold split3 sharp three insertOne two
  rw [show y+x=x+y by ring,show y+z+x=x+y+z by ring]
  simp only [show x-(x+y) = -y by ring,show y-(x+y)= -x by ring,
    show x+y-(x+y+z)= -z by ring,show x-(x+y+z)= -(y+z) by ring,
    show y-(x+y+z)= -(x+z) by ring,show y-(y+z)= -z by ring,
    show y+z-(x+y+z)= -x by ring,powE_neg]
  ring

theorem triple_three (i j k : ℕ) : Triple (three i j k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, split_sharp i j k⟩
  · intro x y z hx hy hz
    have h := (double_two j k).polynomial
    have A := h x y hx hy
    have B := h x z hx hz
    have C := h y z hy hz
    exact (((hx.pow _).mul C).add (((hx.sub hy).pow _).mul (B.sub C))).add
      (((hy.sub hz).pow _).mul (A.sub B))
  · intro x y z
    unfold three insertOne
    rw [show -x - -y = -(x-y) by ring,show -y - -z = -(y-z) by ring]
    simp only [powE_neg,two_neg]
  · intro x y z
    simp only [split_three,powE_neg]
  · intro y z
    simp [split_three]
  · intro x
    rw [show split3 (three i j k) x = (fun y z => powE i x * two j k y z +
        powE j x * two i k y z + powE k x * two i j y z) from
          funext (fun y => funext (split_three i j k x y))]
    exact (((double_two j k).scale _).add ((double_two i k).scale _)).add
      ((double_two i j).scale _)

set_option maxHeartbeats 2000000 in
theorem noPos_split (h : NoPositive f) : NoPositive (split3 f) := by
  intro x y z
  linear_combination (norm := (simp only [split3,trim,evenSum,neg_zero];ring))
    h x y z + h y x z + h y z x

theorem Triple.slice (hf : Triple f) (h : NoPositive f) (x y z : ℂ) :
    pos2 (split3 f x) y z = 0 := by
  have e (a b : ℂ) : evenSum (split3 f) x a b =
      2 * (split3 f x a b + split3 f x (-a) b) := by
    have t1 := (hf.dbl x).neg (-a) b
    rw [neg_neg] at t1
    unfold evenSum
    rw [hf.even,hf.even,t1,(hf.dbl x).neg]
    ring
  have h0 (a b : ℂ) : evenSum (split3 f) 0 a b = 0 := by simp [evenSum,hf.zero]
  have ha := (hf.dbl x).neg y 0
  rw [neg_zero] at ha
  have w := noPos_split h x y z
  unfold trim at w
  simp only [e,h0,neg_zero,ha] at w
  unfold pos2
  linear_combination w / 4

theorem Triple.vanish (hf : Triple f) (h : ∀ x y z, pos3 f x y z = 0) :
    ∀ x y z, f x y z = 0 := by
  have hz : NoPositive f := by
    intro x y z
    have e := h x y z
    unfold pos3 at e
    linear_combination 4 * e
  have hs : Shuff f := fun x => (hf.dbl x).zero (hf.slice hz x)
  have ht : Shuff (sharp f) := by
    intro x y z
    exact (hf.compat x y z).trans (hs x y (y+z))
  exact project_injective hf.polynomial hf.neg hs ht hz

end
end BrownThree
