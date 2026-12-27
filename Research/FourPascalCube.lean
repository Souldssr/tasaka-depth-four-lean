import FourPascalReflect

/-! # A symmetric triple series determined by its four-variable reflections -/
namespace TasakaFour.Pascal
noncomputable section
open Finset

def evenRow (h : ℕ) (w : ℕ → ℚ) (k : ℕ) : ℚ := series 2 h w (2*h+2+2*k)

theorem evenRow_zero {h : ℕ} {w : ℕ → ℚ} (z : ∀ k ≤ h, evenRow h w k = 0) :
    ∀ i ≤ h, w i = 0 :=
  independent (low:=2*h+2) (by omega)
    ⟨fun k => 2*h+2+2*k,fun k hk => ⟨by dsimp only; omega,Or.inl (z k (by omega))⟩,
      fun _ _ => by dsimp only; omega⟩

theorem cube_zero {h n : ℕ} (hn : 3*h+1≤n) (w : ℕ → ℕ → ℕ → ℚ)
    (a : ∀ i j k, evenRow h (w i j) k = evenRow h (w k j) i)
    (b : ∀ i j k, evenRow h (w i j) k = evenRow h (w i k) j)
    (r : ∀ i j k l, i+j+k+l=n → evenRow h (w i j) k = evenRow h (w i j) l) :
    ∀ i ≤ h, ∀ j ≤ h, ∀ k ≤ h, w i j k = 0 := by
  intro i hi j hj
  suffices H : ∀ m, ∀ i ≤ h, ∀ j ≤ h, i+j=m → ∀ k ≤ h, w i j k = 0 from H _ i hi j hj rfl
  clear i hi j hj
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi j hj e
    by_cases wide : i+j ≤ h
    · apply reflect_zero (x:=2*h+2) (N:=n-m) le_rfl (by omega)
      exact fun k l t => r i j k l (by omega)
    have low (i j k : ℕ) (u : i ≤ h) (v : j ≤ h) (p : i+j < m) :
        evenRow h (w i j) k = 0 := by
      unfold evenRow series
      apply sum_eq_zero
      intro d hd
      rw [ih _ p i u j v rfl d (by have := mem_range.mp hd; omega),mul_zero]
    let t (k : ℕ) := if k < i then k else n-m-h+k
    have y (k : ℕ) (hk : k ≤ h) : evenRow h (w i j) (t k) = 0 := by
      dsimp only [t]
      split
      · rw [a]
        exact low _ _ _ (by omega) hj (by omega)
      rw [r i j _ (h-k) (by omega),b]
      exact low _ _ _ hi (by omega) (by omega)
    apply independent (w:=w i j) (b:=2) (m:=h) (low:=2*h+2) (by omega)
    refine ⟨fun k => 2*h+2+2*t k,fun k hk => ⟨by dsimp only; omega,Or.inl (y k (by omega))⟩,?_⟩
    intro k hk
    dsimp only [t]
    split_ifs <;> omega

#print axioms TasakaFour.Pascal.cube_zero
end
end TasakaFour.Pascal
