import FourSmallInputs
import FourBand

/-!
# A right kernel cannot have all its brackets in a short interval

Three consecutive extractions, first on the last two letters of the
input, then on the middle two, then on the first two. At the third
extraction only the skew part occurs. We count only the smaller
index of each unequal pair.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n l w : ℕ} {q : Rows n}

theorem shortRow_ne {a b : ℕ} {f : Slice} (h : shortRow a b f ≠ 0) :
    ∃ x y, x+y=a+b ∧ f x y ≠ 0 := by
  by_contra! bad
  apply h
  unfold shortRow
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [bad (a+b-i) i (by omega),mul_zero]

structure Balanced (l w : ℕ) (q : Rows n) : Prop where
  low : MinSupport l (allBrackets n q)
  high : Box n (l+w) (values (allBrackets n q))

namespace Balanced
variable (p : Balanced l w q)
include p

theorem bounds {x y j r : ℕ} (h : bracket (values q) x y j r ≠ 0) :
    x+y+j+r=n ∧ l≤x ∧ l≤y ∧ l≤j ∧ l≤r ∧ x≤l+w ∧ y≤l+w ∧ j≤l+w ∧ r≤l+w := by
  rw [← allBrackets_values] at h
  have := p.low x y j r h
  have := p.high x y j r h
  omega

theorem inner_bounds {d r j v : ℕ} (h : innerRow q d r j v ≠ 0) :
    l≤j ∧ j≤l+w ∧ l≤r ∧ r≤l+w := by
  obtain ⟨x,y,_,e⟩ := shortRow_ne h
  have := p.bounds e
  omega

theorem middle_zero (hq : Vanishes (Z n) q)
    (d a r u : ℕ) (ha : a<l) (hr : l≤r) (hu : r+u+w+2≤2*l) (ht : d+a+r+u=n) :
    middleRow q d a r u = 0 := by
  refine small_rows (l := l) (w := w) (middleRow q d a) ?_ (by omega : l ≤ r+u) hu ?_ r u rfl
  · intro i j _ ne
    obtain ⟨x,y,_,e⟩ := shortRow_ne ne
    exact (p.inner_bounds e).2.2
  · intro b c e hb hc _
    exact small_outer p.low hq d a b c ha hb hc (by omega)

theorem inner_zero (hq : Vanishes (Z n) q)
    (d r j v : ℕ) (hv : 4*w+3+v≤l) (ht : d+v+j+r=n) :
    innerRow q d r j v = 0 := by
  by_contra ne
  have := p.inner_bounds ne
  apply ne
  refine small_rows (l := l) (w := w) (innerRow q d r) ?_ (by omega : l ≤ j+v)
    (by omega) ?_ j v rfl
  · intro i u _ nz
    have := p.inner_bounds nz
    omega
  · intro a u e ha _ ha'
    exact p.middle_zero hq d a r u ha (by omega) (by omega) (by omega)

theorem initial_row (hq : Vanishes (Z n) q) (S j r k : ℕ)
    (hk : 4*w+3+k≤l) (he : S+j+r=n) (hs : 2*l≤S) :
    pair (S-k) S (fun x y => bracket (values q) x y j r) = 0 := by
  let f := fun x y => bracket (values q) x y j r
  have z : jump (S-k) k f = 2*innerRow q (S-k) r j k := by
    unfold jump innerRow shortRow f
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [bracket_swap _ i (S-k+k-i)]
    ring
  rw [p.inner_zero hq _ _ _ _ hk (by omega),mul_zero] at z
  have e := jump_flip (S-k) k f
  have lo : f (S-k) k = 0 := by
    by_contra ne
    have := p.bounds ne
    omega
  have lo' : f k (S-k) = 0 := by
    by_contra ne
    have := p.bounds ne
    omega
  rw [lo,lo',zero_add,zero_add,z,show S-k+k=S by omega] at e
  exact e

theorem zero (hq : Vanishes (Z n) q) (hw : 4*w+3+(w-1)/2 ≤ l) :
    allBrackets n q = 0 := by
  apply (allBrackets_zero _).mpr
  intro x y j r
  by_contra ne
  have := p.bounds ne
  let S := x+y
  let f := fun i k => bracket (values q) i k j r
  let a := max l (S-(l+w))
  have b : Band f S a ((w-1)/2) := by
    intro i k e h ng
    have nf : f i k ≠ 0 := by
      intro z
      apply ng
      unfold f at *
      rw [bracket_swap _ k i,z,neg_zero]
    have := p.bounds nf
    unfold a
    omega
  have eq : ∀ k, k ≤ (w-1)/2 → pair (S-k) S f = 0 := by
    intro k hk
    exact p.initial_row hq S j r k (by omega) (by unfold S; omega) (by unfold S; omega)
  have sm := b.initial eq x y rfl
  unfold f at sm
  rw [bracket_swap _ y x] at sm
  exact ne (by linarith)

end Balanced
#print axioms TasakaFour.Column.Balanced.zero
end
end TasakaFour.Column
