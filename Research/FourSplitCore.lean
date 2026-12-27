import FourSplitMatrix

/-! # Removing the two forced sides of the symmetric table -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
namespace SplitTable
variable {a b m k : ℕ} {g v : ℕ → ℚ} {Z : Slice}

def interiorRow (g : ℕ → ℚ) (r : ℕ) :=
  ∑ k ∈ range (r+1), bin (r+2) (k+1) * g k

def Core (m : ℕ) : Prop :=
  ∀ Z : Slice, (∀ i j, i+j ≤ m → Z i j = Z j i) →
    (∀ i j r, i+j+r=m → interiorRow (Z i) r + interiorRow (Z j) r = 0) →
    ∀ i j, i+j ≤ m → Z i j = 0

theorem step (g : ℕ → ℚ) (e : g 0 = 0) (r : ℕ) :
    pas g (r+1) = interiorRow (fun i => g (i+1)) r := by
  rw [pas,sum_range_succ',e,mul_zero,add_zero]
  rfl

theorem side (e : Balanced n Z) (z : ∀ i ≤ n, Z i 0 = 0)
    (w : ∀ i j, 0 < i → 0 < j → i+j < n → Z i j = 0)
    (i j : ℕ) (h : i+j ≤ n) : Z i j = 0 := by
  rcases i.eq_zero_or_pos with rfl|u
  · rw [e.sym _ _ h,z j (by omega)]
  rcases j.eq_zero_or_pos with rfl|t
  · exact z i (by omega)
  rcases h.eq_or_lt with l|l
  · have v := e.sum i 0 j (by omega)
    have y : pas (Z 0) j = 0 := by
      apply sum_eq_zero
      intro k hk
      have := mem_range.mp hk
      rw [e.sym 0 k (by omega),z k (by omega),mul_zero]
    have x : (∑ k ∈ range j, bin (j+1) k * Z i k) = 0 := by
      apply sum_eq_zero
      intro k hk
      have := mem_range.mp hk
      rcases k.eq_zero_or_pos with rfl|d
      · rw [z _ (by omega),mul_zero]
      rw [w _ _ u d (by omega),mul_zero]
    rw [y,add_zero,pas,sum_range_succ,x,zero_add] at v
    exact (mul_eq_zero.mp v).resolve_left (adjacent_ne j)
  exact w _ _ u t l

theorem of_core (c : Core m) : Rigid (m+3) := by
  intro Z e z
  apply side e z
  have s (i j : ℕ) (t : i+j ≤ m) : Z (i+1) (j+1) = Z (j+1) (i+1) :=
    e.sym _ _ (by omega)
  have v (i j r : ℕ) (t : i+j+r=m) :
      interiorRow (fun k => Z (i+1) (k+1)) r + interiorRow (fun k => Z (j+1) (k+1)) r = 0 := by
    rw [← step _ (z (i+1) (by omega)),← step _ (z (j+1) (by omega))]
    exact e.sum _ _ _ (by omega)
  rintro (_|i) (_|j) u t h
  all_goals first | omega | exact c (fun i j => Z (i+1) (j+1)) s v i j (by omega)

theorem rigid_small (h : n ≤ 2) : Rigid n :=
  fun _ e z => side e z (fun _ _ _ _ _ => by omega)

end SplitTable
#print axioms TasakaFour.Column.Curvature.SplitTable.of_core
#print axioms TasakaFour.Column.Curvature.SplitTable.rigid_small
end
end TasakaFour.Column.Curvature
