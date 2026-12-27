import FourGridRecover
import FourTop

/-!
# An extra moment from five small values of a complementary index

The sum in the equation for (k,u) involves one row of g and one row of
h with the indices exchanged. Subtraction gives a symmetric matrix,
to which the polynomial identity applies.
-/
namespace TasakaFour.Column.Grid
noncomputable section
open Finset Moments
variable {m : ℕ} {g h : ℕ → Slice}

theorem first (hm : 10 ≤ m) (f : Slice)
    (hb : ∀ i j, f i j ≠ f j i → i ≤ m ∧ j ≤ m)
    (e : pair (2*m-2) (2*m-2) f = 0) :
    ∀ i j, i+j=2*m-2 → f i j = f j i := by
  apply diagonal
  intro k hk
  have card : ((range (2*m-2+1)).filter fun i =>
      i < 2*m-2-i ∧ f i (2*m-2-i) ≠ f (2*m-2-i) i).card ≤ 1 := by
    refine le_trans (card_le_card (t := {m-2}) ?_) (by simp)
    intro i hi
    obtain ⟨_,hl,hne⟩ := mem_filter.mp hi
    have := hb i _ hne
    rw [mem_singleton]
    omega
  have : k=0 := by omega
  simpa only [this,Nat.sub_zero] using e

theorem next_row (hm : 10 ≤ m) (bg : Bounded m g) (z : momentRow m g 1 0 = 0)
    (e : momentRow m g 1 1 = 0) :
    ∀ i j, i+j=2*m-3 → g 1 i j = g 1 j i := by
  apply diagonal
  intro k hk
  have card : ((range (2*m-3+1)).filter fun i =>
      i < 2*m-3-i ∧ g 1 i (2*m-3-i) ≠ g 1 (2*m-3-i) i).card ≤ 2 := by
    refine le_trans (card_le_card (t := range 2 |>.image (fun x => x+(m-3))) ?_) ?_
    · intro i hi
      obtain ⟨_,hl,hne⟩ := mem_filter.mp hi
      have := bg 1 i _ hne
      exact mem_image.mpr ⟨i-(m-3),mem_range.mpr (by omega),by omega⟩
    · exact card_image_le.trans_eq (card_range _)
  have he : momentRow m g 1 k = 0 := by
    have : k=0 ∨ k=1 := by omega
    rcases this with rfl|rfl <;> assumption
  unfold momentRow at he
  rw [show 2*m-2-1=2*m-3 by omega] at he
  exact (div_eq_zero_iff.mp he).resolve_right (scale_ne _)

def Coupled (m : ℕ) (g h : ℕ → Slice) : Prop :=
  ∀ k u, k ≤ 4 → u ≤ 4 → k+u ≤ 7 → momentRow m g k u + momentRow m h u k = 0

theorem coupled (hm : 10 ≤ m) (bg : Bounded m g) (bh : Bounded m h)
    (h₀ : ∀ i j, i+j=2*m-2 → g 0 i j = g 0 j i)
    (eq : Coupled m g h) :
    ∀ i j, i+j=2*m-3 → g 1 i j = g 1 j i ∧ h 1 i j = h 1 j i := by
  have gf (u : ℕ) : momentRow m g 0 u = 0 := by
    unfold momentRow
    rw [Nat.sub_zero,pair_sym h₀,zero_div]
  have hf (u : ℕ) : momentRow m h 0 u = 0 := by
    have e := eq 0 0 (by decide) (by decide) (by decide)
    rw [gf,zero_add] at e
    unfold momentRow at *
    simp only [Nat.sub_zero] at e ⊢
    rw [pair_sym (first hm (h 0) (bh 0) ((div_eq_zero_iff.mp e).resolve_right (scale_ne _))),zero_div]
  let U := fun k u => momentRow m g k u - momentRow m h k u
  have sym (k u : ℕ) (hk : k ≤ 4) (hu : u ≤ 4) : U k u = U u k := by
    by_cases h₁ : k=u
    · rw [h₁]
    unfold U
    linear_combination eq k u hk hu (by omega) - eq u k hu hk (by omega)
  have z (k : ℕ) (hk : k ≤ 4) : ∑ u ∈ range 5, coeff ((m:ℚ)-10) k u * U k u = 0 := by
    by_cases e : k=0
    · simp [U,e,gf,hf]
    simp only [U,mul_sub,sum_sub_distrib,row_relation hm g bg k (by omega) hk,
      row_relation hm h bh k (by omega) hk,sub_zero]
  have hx : 0 ≤ (m:ℚ)-10 := sub_nonneg.mpr (by exact_mod_cast hm)
  have e := detect hx U sym z
  unfold U at e
  have e' := eq 1 1 (by decide) (by decide) (by decide)
  have a := eq 0 1 (by decide) (by decide) (by decide)
  have b := eq 1 0 (by decide) (by decide) (by decide)
  rw [gf,zero_add] at a
  rw [hf,add_zero] at b
  intro i j hsum
  exact ⟨next_row hm bg b (by linarith) i j hsum,next_row hm bh a (by linarith) i j hsum⟩

#print axioms TasakaFour.Column.Grid.coupled
end
end TasakaFour.Column.Grid
