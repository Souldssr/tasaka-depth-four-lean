import FourLineExtract

/-! # Exact division by a coordinate after restriction to its zero plane -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def Regular (F : Box) : Prop := Poly (fun v => F (v 0) (v 1) (v 2) (v 3))

theorem Regular.subst (p : Regular F) {a x y z : Four}
    (ha : Poly a) (hx : Poly x) (hy : Poly y) (hz : Poly z) :
    Poly (fun v => F (a v) (x v) (y v) (z v)) := by
  apply Poly.comp p (v:=fun v => ![a v,x v,y v,z v])
  intro i
  fin_cases i
  · exact ha
  · exact hx
  · exact hy
  · exact hz

theorem Regular.slice (p : Regular F) (a : ℂ) : Poly3 (F a) := by
  intro x y z hx hy hz
  exact p.subst (Poly.cn a) hx hy hz

theorem Regular.line (p : Regular F) {a x y z : ℂ → ℂ}
    (ha : Poly1 a) (hx : Poly1 x) (hy : Poly1 y) (hz : Poly1 z) :
    Poly1 (fun t => F (a t) (x t) (y t) (z t)) := by
  apply Poly.line p (u:=fun t => ![a t,x t,y t,z t])
  intro i
  fin_cases i
  · exact ha
  · exact hx
  · exact hy
  · exact hz

theorem factor_coord {p : Four} (hp : Poly p) (j : Fin 4) :
    ∃ q : Four, Poly q ∧ ∀ v, p v - p (Function.update v j 0) = v j * q v := by
  induction hp with
  | cn a => exact ⟨_,Poly.cn 0, fun _ => by ring⟩
  | add _ _ he hf =>
    obtain ⟨a,pa,ha⟩ := he
    obtain ⟨b,pb,hb⟩ := hf
    exact ⟨_,pa.add pb,fun v => by linear_combination ha v + hb v⟩
  | @mulVar a pa i ih =>
    by_cases e : j=i
    · subst i
      exact ⟨_,pa,fun v => by simp only [Function.update_self]; ring⟩
    obtain ⟨b,pb,hb⟩ := ih
    refine ⟨_,pb.mulVar i,fun v => ?_⟩
    simp only [Function.update_of_ne (Ne.symm e)]
    linear_combination v i * hb v

theorem Regular.divide (p : Regular F) (h : ∀ x y z, F 0 x y z = 0) :
    ∃ G : Box, Regular G ∧ ∀ a x y z, F a x y z = a * G a x y z := by
  obtain ⟨q,pq,hq⟩ := factor_coord p 0
  refine ⟨fun a x y z => q ![a,x,y,z],?_,fun a x y z => ?_⟩
  · apply pq.comp (v:=fun v => ![v 0,v 1,v 2,v 3])
    intro i
    fin_cases i
    all_goals exact Poly.var _
  · have u := hq ![a,x,y,z]
    simp only [Function.update_self,Function.update_of_ne (by decide : (1:Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2:Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3:Fin 4) ≠ 0)] at u
    change F a x y z - F 0 x y z = a * q ![a,x,y,z] at u
    rwa [h,sub_zero] at u

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Regular.divide
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
