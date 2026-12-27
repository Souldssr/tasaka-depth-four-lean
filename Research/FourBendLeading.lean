import FourBend

/-! # The leading difference in the total of the last pair -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {a b : ℕ}

def tiltEdge (g : Slice) (x y : ℕ) : ℚ :=
  bin (x+1) x * lowerSum g (y+1) x - bin (y+1) y * lowerSum g (x+1) y

def columnAt (F : Tensor) (a b : ℕ) : Slice := fun i j => F i j a b

def forward (F : Tensor) (a b : ℕ) : Slice := columnAt F (a+1) b - columnAt F a (b+1)

theorem tilt_sub (g h : Slice) (x y : ℕ) :
    tiltEdge (g-h) x y = tiltEdge g x y - tiltEdge h x y := by
  simp only [tiltEdge,lowerSum,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

theorem TailBound.leading (h : TailBound F (a+b+1))
    (sk : ∀ i j k m, F i j k m = -F j i k m) (x y : ℕ) :
    spin F (x+1) (y+1) a b = tiltEdge (columnAt F (a+1) b) x y := by
  have r (i j z : ℕ) (hz : 0 < z) :
      rotateThree (fun i j k => F i j k b) a i j z =
      (if i=0 then F j z (a+1) b else 0) - (if j=0 then F i z (a+1) b else 0) := by
    rw [rotateThree,h _ _ _ _ (by omega),zero_add]
    have v (i j : ℕ) : F j z (a+i+1) b = if i=0 then F j z (a+1) b else 0 := by
      split
      · rename_i e; rw [e,add_zero]
      exact h _ _ _ _ (by omega)
    rw [sk z i,v,v,sub_eq_add_neg]
  have left (x y : ℕ) :
      (∑ i ∈ range (x+1), ∑ j ∈ range (y+1),
        bin (x+1) i * bin (y+1) j *
          (if i=0 then F j (x+1+(y+1)-i-j-1) (a+1) b else 0)) =
      bin (x+1) x * lowerSum (columnAt F (a+1) b) (y+1) x := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp only [ite_true,tsub_zero,lowerSum,columnAt,mul_sum]
      have v : bin (x+1) 0 = bin (x+1) x := by
        simpa using (bin_rev (x+1) 0 (by omega)).symm
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [v,show x+1+(y+1)-i-1=y+1+x-i by omega,mul_assoc]
    intro i _ ne
    simp [ne]
  unfold spin curvature tiltEdge
  trans ∑ i ∈ range (x+1), ∑ j ∈ range (y+1), bin (x+1) i * bin (y+1) j *
    ((if i=0 then F j (x+1+(y+1)-i-j-1) (a+1) b else 0) -
      (if j=0 then F i (x+1+(y+1)-i-j-1) (a+1) b else 0))
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hi
    have := mem_range.mp hj
    rw [r _ _ _ (by omega)]
  simp only [mul_sub,sum_sub_distrib]
  rw [left,← left y x]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [mul_comm (bin (x+1) i),show x+1+(y+1)-i-j-1=y+1+(x+1)-j-i-1 by omega]

theorem TailBound.difference (h : TailBound (bracket f) (a+b+1)) (w : PairZero f)
    (x y : ℕ) : bend (bracket f) (x+1) (y+1) a b =
      tiltEdge (forward (bracket f) a b) x y := by
  have h' : TailBound (bracket f) (b+a+1) := by rwa [add_comm b]
  have v : columnAt (bracket f) (b+1) a = columnAt (bracket f) a (b+1) :=
    funext fun i => funext fun j => w i j (b+1) a
  rw [bend,h.leading (bracket_swap f),h'.leading (bracket_swap f),forward,tilt_sub,v]

#print axioms TasakaFour.Column.Curvature.TailBound.leading
#print axioms TasakaFour.Column.Curvature.TailBound.difference
end
end TasakaFour.Column.Curvature
