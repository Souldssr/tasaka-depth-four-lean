import FourFaceConditions

/-!
# The two free entries in a slice of the maximal first face

After dividing by the adjacent binomial factors the upper face
has symmetric moments. Hence the skew part of the last face is
an extended even period on each fixed third index.
-/
namespace TasakaFour.Column
noncomputable section
open Finset Moments
variable {n A : ℕ} {q : Tensor}

namespace FaceConditions
variable (p : FaceConditions n A q)
include p

theorem positive_slots (i j k : ℕ) (h : q A i j k ≠ 0) : 0 < i ∧ 0 < j ∧ 0 < k := by
  have z (a b : ℕ) := skip_zero p.eq p.box A a b 0 le_rfl
  constructor
  · by_contra! t
    apply h
    rw [show i=0 by omega,p.symmetric,p.fst,z]
  constructor
  · by_contra! t
    apply h
    rw [show j=0 by omega,p.fst,z]
  · by_contra! t
    apply h
    rw [show k=0 by omega,z]

/-- The two maximal first indices cannot occur together. This uses
the strict inequality for the last binomial in a triangular row. -/
theorem corner (i j : ℕ) : q A (A+1) i j = 0 := by
  have g (a b : ℕ) : q A a b (A+1) = q A (A+1) a b := by
    rw [p.fst a b,p.symmetric a (A+1)]
  have v := p.overlap A i j
  have sy (a b : ℕ) : q A a b (A+1) = q A b a (A+1) := p.symmetric a b _
  rw [two_eq,pair_sym (g := fun a b => q A a b (A+1)) (fun a b _ => sy a b),
    add_zero,g] at v
  have t := p.front A i j
  rw [← v] at t
  exact (mul_eq_zero.mp
    (show (bin (A+1) A - 1) * q A (A+1) i j = 0 by linear_combination -t)).resolve_left
      (sub_pos.mpr (bin_next_gt A)).ne'

theorem top_limit (i j k : ℕ) (h : q A i j k ≠ 0) :
    i ≤ A ∧ j ≤ A ∧ k ≤ A := by
  have := p.box _ _ _ _ h
  have hi : i ≠ A+1 := by intro e; apply h; rw [e,p.corner]
  have hj : j ≠ A+1 := by
    intro e
    apply h
    rw [e,p.symmetric,p.corner]
  have hk : k ≠ A+1 := by
    intro e
    apply h
    rw [e,p.fst,p.symmetric,p.corner]
  omega

theorem moment (i j k : ℕ) :
    jump (j+1) i (fun a b => q a b k (A+1)) = -q A (i+1) (j+1) k / bin (i+1) i := by
  rw [p.front,p.back]
  have ne : bin (i+1) i ≠ 0 := by have := bin_next_gt i; linarith
  field_simp

theorem coefficient {s i j : ℕ} (k : ℕ) (e : i+j=s) :
    Period.coeff (s+1) (fun a b => q a b k (A+1)) i =
    -2 * q A (i+1) (j+1) k / (scale (i+1)*scale (j+1)) := by
  rw [Period.coeff_jump _ e,p.moment,div_div]
  apply (div_eq_div_iff _ (mul_ne_zero (scale_ne _) (scale_ne _))).mpr
  · linear_combination 2*q A (i+1) (j+1) k * scale (j+1) * bin_adjacent i
  · exact mul_ne_zero (by have := bin_next_gt i; linarith)
      (mul_ne_zero (scale_ne _) (scale_ne _))

theorem period (s k : ℕ) (x y : ℚ) :
    let G := Period.form (s+1) (fun a b => q a b k (A+1))
    G x y = G (x-y) y + G x (x-y) := by
  refine Period.period (Period.shift_of_pal ?_) x y
  intro i j e
  rw [p.coefficient k e,p.coefficient k (i:=j) (j:=i) (by omega),p.symmetric]
  ring

theorem slice_bound {i j k : ℕ} (h : q A (i+1) (j+1) k ≠ 0) :
    3*(i+j) ≤ 4*A := by
  by_contra! bad
  let f : Slice := fun a b => q a b k (A+1)
  let s := i+j
  have bounds (x y : ℕ) (ne : f x y ≠ 0) : x ≤ A ∧ y ≤ A+1 :=
    ⟨p.first x y _ _ ne,(p.box _ _ _ _ ne).2.2.1⟩
  have b : Band f (s+1) (s-A) (s-A-1) := by
    intro x y e lt ne
    by_cases z : f x y = 0
    · have := bounds y x (fun a => ne (z.trans a.symm))
      unfold s at *
      omega
    · have := bounds x y z
      unfold s at *
      omega
  have sym : ∀ a b, a+b=s+1 → f a b = f b a := by
    apply b.initial
    intro l hl
    have z (x y : ℕ) (e : A+1 < x) : f x y = 0 ∧ f y x = 0 := by
      constructor
      · by_contra ne
        have := bounds x y ne
        omega
      · by_contra ne
        have := bounds y x ne
        omega
    obtain ⟨z₁,z₂⟩ := z (s-l+1) l (by omega)
    have v : q A (l+1) (s-l+1) k = 0 := by
      by_contra ne
      have := p.box _ _ _ _ ne
      omega
    have e := jump_flip (s-l+1) l f
    rw [z₁,z₂,zero_add,zero_add,show s-l+1+l=s+1 by omega] at e
    rw [show s+1-l=s-l+1 by omega,e]
    unfold f
    rw [p.moment,v,neg_zero,zero_div]
  have z : jump (j+1) i f = 0 := by
    apply jump_low
    intro l hl
    unfold s at *
    rw [sym (j+1+i-l) l (by omega)]
  unfold f at z
  rw [p.moment] at z
  exact (div_ne_zero (neg_ne_zero.mpr h) (by have := bin_next_gt i; linarith)) z

end FaceConditions
#print axioms TasakaFour.Column.FaceConditions.corner
#print axioms TasakaFour.Column.FaceConditions.top_limit
#print axioms TasakaFour.Column.FaceConditions.period
#print axioms TasakaFour.Column.FaceConditions.slice_bound
end
end TasakaFour.Column
