import FourEdgeDivision

/-! # Polynomial dependence of a linear reading on the other parameters -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}
open Polynomial

theorem cn1 (c : ℂ) : Poly1 (fun _ => c) :=
  ⟨C c,fun _ => eval_C.symm⟩

theorem var1 : Poly1 (fun t => t) :=
  ⟨Polynomial.X,fun _ => eval_X.symm⟩

theorem shift1 (c : ℂ) : Poly1 (fun t => c+t) :=
  ⟨C c + Polynomial.X,fun _ => by rw [eval_add,eval_X,eval_C]⟩

theorem times1 (c : ℂ) : Poly1 (fun t => c*t) :=
  ⟨C c * Polynomial.X,fun _ => by rw [eval_mul,eval_X,eval_C]⟩

theorem cancel_off {h : ℂ → ℂ} (p : Poly1 h) (e : ∀ a : ℂ, a ≠ 0 → h a = 0)
    (a : ℂ) : h a = 0 := by
  apply p.zeros (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))) _ a
  exact fun b hb => e b hb.2

def preMul : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun h t := h t * t
  map_add' f g := by funext t; exact add_mul (f t) (g t) t
  map_smul' c f := by funext t; exact mul_assoc (c:ℂ) (f t) t

theorem poly_read {p : Four} (hp : Poly p) (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) :
    Poly (fun v => L (fun t => p (Function.update v 0 t))) := by
  induction hp generalizing L with
  | cn a => exact Poly.cn _
  | @add f g _ _ hi hj =>
    convert (hi L).add (hj L) using 1
    funext v
    exact map_add L (fun t => f (Function.update v 0 t)) (fun t => g (Function.update v 0 t))
  | @mulVar f _ i ih =>
    by_cases e : i=0
    · subst i
      simp only [Function.update_self]
      exact ih (L.comp preMul)
    convert (ih L).mulVar i using 1
    funext v
    simp only [Function.update_of_ne e]
    have h : (fun t => f (Function.update v 0 t) * v i) =
        v i • (fun t => f (Function.update v 0 t)) := by funext t; exact mul_comm _ _
    rw [h,map_smul,smul_eq_mul,mul_comm]

theorem Regular.read (p : Regular F) (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) :
    Poly3 (fun x y z => L (fun t => F t x y z)) := by
  have ht := poly_read p L
  simp only [Function.update_self,Function.update_of_ne (by decide : (1:Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2:Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3:Fin 4) ≠ 0)] at ht
  exact Regular.slice (F:=fun _ x y z => L (fun t => F t x y z)) ht 0

theorem on_line (p : Poly3 f) {x y z : ℂ → ℂ}
    (hx : Poly1 x) (hy : Poly1 y) (hz : Poly1 z) :
    Poly1 (fun t => f (x t) (y t) (z t)) :=
  Regular.line (F:=fun _ => f) (p _ _ _ (.var 1) (.var 2) (.var 3)) (cn1 0) hx hy hz

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Regular.read
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
