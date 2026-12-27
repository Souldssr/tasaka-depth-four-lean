import FourGraphEdge

/-! # Extracting and inverting a symmetric sum of three incident edge terms -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

def fan (g : Edges) : Edges := fun p x y z w =>
  g p y x z w + g p z x w y + g p w x y z

def orient (g : Edges) : Edges := fun p x y z w =>
  fan g p x y z w - fan g x p y z w

namespace Laws
variable {g : Edges} (h : Laws g)
include h

theorem extract (p x y z w : ℂ) :
    walk g p x y z w + walk g p x z w y + walk g p x w y z +
    walk g p x y w z + walk g p x z y w + walk g p x w z y =
    orient g p x y z w := by
  have px := h.cyc p x w y z
  have pz := h.cyc p z w x y
  have py := h.cyc p y w x z
  have pw := h.cyc p w x y z
  have xy := h.cyc x y p w z
  have xz := h.cyc x z p w y
  have wx := h.cyc w x p y z
  unfold walk orient fan
  simp only [h.flip z w,h.flip w p,h.flip y p,h.flip x w,
    h.flip z p,h.flip y w,h.flip z y,h.last] at px pz py pw xy xz wx ⊢
  linear_combination 2*px - pz - py - pw + xy + xz - wx

theorem invert (p x y z w : ℂ) :
    2 * walk g p x y z w =
    orient g x y p z w - orient g x z p y w + orient g x w p y z -
    orient g y z p x w - orient g y w p x z + orient g z w p x y := by
  have yz := h.cyc y z p w x
  have px := h.cyc p x w y z
  have pw := h.cyc p w x y z
  have py := h.cyc p y w x z
  have pz := h.cyc p z w x y
  unfold walk orient fan
  simp only [h.flip z w,h.flip w p,h.flip x p,h.flip x w,
    h.flip y p,h.flip y w,h.flip z p,h.flip z y,
    h.flip y x,h.flip z x,h.last] at yz px pw py pz ⊢
  linear_combination 2*yz + px - pw - py + pz

end Laws

theorem symmetric_iff (h : Primitive v) :
    C₄ n v = 0 ↔ ∀ x y z w, fan (edge evenShift v) x y 0 z w =
      fan (edge evenShift v) y x 0 z w := by
  have g := edge_laws even_sym v
  constructor
  · intro c x y z w
    have e (p x y z w : ℂ) (a : p=0 ∨ x=0 ∨ y=0 ∨ z=0 ∨ w=0) :
        walk (edge evenShift v) p x y z w = 0 := by
      rw [walk_edge even_sym,← whole_eq even_sym h,(faces_iff h).mpr c _ _ _ _ _ a,mul_zero]
    apply sub_eq_zero.mp
    change orient (edge evenShift v) x y 0 z w = 0
    rw [← g.extract]
    simp only [e _ _ 0 _ _ (by simp),e _ _ _ 0 _ (by simp),e _ _ _ _ 0 (by simp),add_zero]
  intro t
  have z (a b u v' : ℂ) : orient (edge evenShift v) a b 0 u v' = 0 :=
    sub_eq_zero.mpr (t a b u v')
  apply (perimeter_iff h).mpr
  intro a b c d
  rw [← walk_edge even_sym]
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [g.invert]
  simp only [z,sub_self,add_zero,mul_zero]

#print axioms TasakaFour.EvenRows.Graph.Laws.extract
#print axioms TasakaFour.EvenRows.Graph.Laws.invert
#print axioms TasakaFour.EvenRows.Graph.symmetric_iff
end Graph
end
end TasakaFour.EvenRows
