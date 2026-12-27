import FourBand
import FourThird

/-! # Detecting a short interval of skew coefficients by jump rows -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {l h t : ℕ} {f : Slice}

theorem jump_interval
    (hs : ∀ i j, i+j=t → f i j ≠ f j i → l ≤ i ∧ i ≤ l+h)
    (A : ℕ → ℕ) (ha : ∀ k ≤ h, l+h < A k ∧ A k ≤ t ∧ jump (A k) (t-A k) f = 0)
    (hi : ∀ k < h, A k < A (k+1)) : ∀ i j, i+j=t → f i j = f j i := by
  let w := fun i => f (t-(l+i)) (l+i) - f (l+i) (t-(l+i))
  have e (k : ℕ) (hk : k ≤ h) : Pascal.series (2*l+2) h w (2*A k+2) = 0 := by
    obtain ⟨hl,hu,eq⟩ := ha k hk
    refine Eq.trans ?_ eq
    unfold jump
    rw [show A k+(t-A k)=t by omega]
    let v := fun i => bin (A k) i * (f (t-i) i - f i (t-i))
    let R := (range (h+1)).image (fun i => l+i)
    calc
      _ = ∑ i ∈ R, v i := by
        unfold R Pascal.series
        rw [sum_image (by intro i _ j _; exact Nat.add_left_cancel)]
        apply sum_congr rfl
        intro i _
        unfold v bin w
        rw [show 2*(A k+1)=2*A k+2 by omega,
          show 2*(l+i+1)=2*l+2+2*i by omega]
      _ = _ := by
        apply sum_subset
        · intro i hi
          obtain ⟨a,he,rfl⟩ := mem_image.mp hi
          have := mem_range.mp he
          exact mem_range.mpr (by omega)
        · intro i he ho
          have := mem_range.mp he
          have hv : f i (t-i) = f (t-i) i := by
            by_contra ne
            have := hs i (t-i) (by omega) ne
            exact ho (mem_image.mpr ⟨i-l,mem_range.mpr (by omega),by omega⟩)
          unfold v
          rw [hv,sub_self,mul_zero]
  have test : Pascal.Chain (Pascal.series (2*l+2) h w) (2*(l+h)+2) (h+1) := by
    refine ⟨fun k => 2*A k+2,?_,?_⟩
    · intro k hk
      have := (ha k (by omega)).1
      exact ⟨by dsimp; omega,Or.inl (e k (by omega))⟩
    · intro k hk
      have := hi k (by omega)
      dsimp only
      omega
  intro i j hij
  by_contra ne
  have := hs i j hij ne
  have z := Pascal.independent (by omega) test (i-l) (by omega)
  unfold w at z
  rw [show l+(i-l)=i by omega,show t-i=j by omega] at z
  exact ne (sub_eq_zero.mp z).symm

#print axioms TasakaFour.Column.jump_interval
end
end TasakaFour.Column
