import FourEdgeVanishing
import Mathlib.Algebra.Polynomial.Taylor

/-! # Uniform degree along the first variable, and selection of the top coefficient -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}
open Polynomial

theorem line_cap {p : Four} (hp : Poly p) :
    ∃ m : ℕ, ∀ v : D, ∃ q : ℂ[X], q.natDegree ≤ m ∧
      ∀ t, p (Function.update v 0 t) = q.eval t := by
  induction hp with
  | cn a => exact ⟨0,fun _ => ⟨C a,by simp,fun _ => eval_C.symm⟩⟩
  | add _ _ hi hj =>
    obtain ⟨i,h⟩ := hi
    obtain ⟨j,s⟩ := hj
    refine ⟨max i j,fun v => ?_⟩
    obtain ⟨f,u,e⟩ := h v
    obtain ⟨g,w,r⟩ := s v
    exact ⟨f+g,natDegree_add_le_of_degree_le (le_max_of_le_left u) (le_max_of_le_right w),
      fun _ => by simp only [e,r,eval_add]⟩
  | mulVar _ i ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m+1,fun v => ?_⟩
    obtain ⟨f,u,e⟩ := h v
    by_cases t : i=0
    · refine ⟨f*Polynomial.X,natDegree_mul_le.trans ?_,fun _ => ?_⟩
      · rw [natDegree_X]; omega
      simp only [e,t,Function.update_self,eval_mul,eval_X]
    refine ⟨f*C (v i),natDegree_mul_le.trans ?_,fun _ => ?_⟩
    · rw [natDegree_C]; omega
    simp only [e,Function.update_of_ne t,eval_mul,eval_C]

def TopAt (F : Box) (m : ℕ) : Prop :=
  (∃ x y z, extract m (fun t => F t x y z) ≠ 0) ∧
  ∀ i, m < i → ∀ x y z, extract i (fun t => F t x y z) = 0

theorem Regular.choose_top (p : Regular F) (a b c d : ℂ) (h : F a b c d ≠ 0) :
    ∃ m, TopAt F m := by
  classical
  obtain ⟨n,hn⟩ := line_cap p
  have cap (i : ℕ) (hi : n < i) (x y z : ℂ) :
      extract i (fun t => F t x y z) = 0 := by
    obtain ⟨q,hq,e⟩ := hn ![0,x,y,z]
    have e' : (fun t => F t x y z) = fun t => q.eval t := by
      funext t
      have u := e t
      simp only [Function.update_self,Function.update_of_ne (by decide : (1:Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2:Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3:Fin 4) ≠ 0)] at u
      exact u
    rw [e',extract_eval,coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi)]
  let P := fun i => ∃ x y z, extract i (fun t => F t x y z) ≠ 0
  obtain ⟨q,e⟩ := p.line var1 (cn1 b) (cn1 c) (cn1 d)
  have u : q ≠ 0 := by
    intro r
    apply h
    exact (e a).trans (by rw [r,eval_zero])
  have s : P q.natDegree :=
    ⟨b,c,d,by rw [funext e,extract_eval]; exact leadingCoeff_ne_zero.mpr u⟩
  have w : q.natDegree ≤ n := by
    by_contra! z
    obtain ⟨l,r,t,v⟩ := s
    exact v (cap _ z l r t)
  refine ⟨Nat.findGreatest P n,Nat.findGreatest_spec w s,?_⟩
  intro i hi x y z
  by_cases t : i ≤ n
  · exact not_ne_iff.mp (fun r => Nat.findGreatest_is_greatest hi t ⟨x,y,z,r⟩)
  exact cap i (by omega) x y z

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Regular.choose_top
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
