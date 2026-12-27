import FourClosedSpace

/-! # A simultaneous measurement of the free grid and the right kernel -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
open LinearMap

abbrev KernelGrid (n : ℕ) := ker (Z n).mulVecLin × (Grid n → ℚ)

variable (l : Readings n →ₗ[ℚ] (Reserve n → ℚ))

def meter (l : Readings n →ₗ[ℚ] (Reserve n → ℚ)) :
    KernelGrid n →ₗ[ℚ] (Ordered n → ℚ) where
  toFun u i := if e : reserved (orderWord i) then
    l (project n u.1.val,u.2) ⟨orderWord i,e⟩ else read n u.1.val (orderWord i)
  map_add' u v := by
    funext i
    change (if e : reserved (orderWord i) then
      l (project n (u.1.val+v.1.val),u.2+v.2) ⟨orderWord i,e⟩ else
      read n (u.1.val+v.1.val) (orderWord i)) = _
    rw [map_add,show (project n u.1.val + project n v.1.val,u.2+v.2) =
      (project n u.1.val,u.2) + (project n v.1.val,v.2) by rfl]
    simp only [map_add,Pi.add_apply]
    split <;> rfl
  map_smul' c u := by
    funext i
    change (if e : reserved (orderWord i) then
      l (project n (c • u.1.val),c • u.2) ⟨orderWord i,e⟩ else
      read n (c • u.1.val) (orderWord i)) = _
    rw [map_smul,show (c • project n u.1.val,c • u.2) =
      c • (project n u.1.val,u.2) by rfl]
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> rfl

theorem meter_zero {u : KernelGrid n} (z : meter l u = 0)
    (v : Quad n) (a : v.b < v.c) (b : v.c < v.d) :
    (if e : reserved v then l (project n u.1.val,u.2) ⟨v,e⟩ else read n u.1.val v) = 0 := by
  obtain ⟨i,rfl⟩ := orderWord_onto v a b
  exact congrFun z i

theorem meter_parts (h : Function.Injective l) {u : KernelGrid n} (z : meter l u = 0) :
    u.1.val ∈ pureSpace n ∧ u.2 = 0 := by
  have t : l (project n u.1.val,u.2) = 0 := by
    funext v
    simpa only [dite_eq_left v.property,Pi.zero_apply] using
      meter_zero l z v.val v.property.1 v.property.2.1
  have e := h (t.trans (map_zero l).symm)
  have hz : Vanishes (Z n) u.1.val := vanishes_iff.mpr (mem_ker.mp u.1.property)
  refine ⟨mem_pure.mpr ⟨hz,congrArg Prod.fst e,?_⟩,congrArg Prod.snd e⟩
  have w : Written 0 u.1.val := by
    intro v a b
    have v0 := meter_zero l z v a b
    rw [t] at v0
    exact v0
  exact w.pair hz

#print axioms TasakaFour.Column.Curvature.meter_parts
end
end TasakaFour.Column.Curvature
