import FourCrownProbe

/-! Restriction to the planes t = 0 and y = 0. A reflection doubles
the multiplicity on its fixed line. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

variable {P : Tri}

def delta (x y : ℂ) := x*y*(x-y)

theorem cancel3 (p : Poly3 P) (w : P 1 2 1 ≠ 0) (q : Poly3 f)
    (e : ∀ t x y, P t x y * f t x y = 0) (t x y : ℂ) : f t x y = 0 :=
  Poly.cancel (p _ _ _ (.var 0) (.var 1) (.var 2))
    (q _ _ _ (.var 0) (.var 1) (.var 2)) ![1,2,1,0] w
    (fun _ => e _ _ _) ![t,x,y,0]

theorem dropT (h : Invariant f) (z : ∀ x y, f 0 x y = 0) :
    DivBy f (fun t _ _ => t^2) := by
  obtain ⟨g,p,e⟩ := split_axis h.poly z
  have l (x y : ℂ) : g 0 x y = 0 := by
    have a := cancel3 (P:=fun t _ _ => t) (fun _ _ _ u _ _ => u) (by norm_num)
      (f:=fun t x y => g (-t) x y + g t x y)
      (fun _ _ _ u v w => (p _ _ _ u.neg v w).add (p _ _ _ u v w))
      (fun t x y => by
        have k := h.even t x y
        rw [e,e] at k
        linear_combination -k) 0 x y
    rw [neg_zero] at a
    linear_combination a/2
  obtain ⟨r,pr,b⟩ := split_axis p l
  exact ⟨fun _ _ _ a _ _ => a.pow 2,r,pr,fun t x y => by rw [e,b,pow_two,mul_assoc]⟩

theorem dropDelta (h : Poly3 f) (a : ∀ t x, f t x 0 = 0)
    (b : ∀ t x, f t 0 x = 0) (c : ∀ t x, f t x x = 0) :
    DivBy f (fun _ x y => delta x y) := by
  have u := (DivBy.start h a).addX 0 (fun t x => by rw [zero_mul,b]) (by norm_num)
  have v := u.addX 1 (fun t x => by rw [one_mul,c]) (by norm_num)
  obtain ⟨r,pr,e⟩ := v.quot
  exact ⟨fun _ _ _ _ x y => (x.mul y).mul (x.sub y),r,pr,fun t x y => by
    rw [e,delta]; ring⟩

theorem dropV (h : Invariant f) (z : ∀ t x, f t x 0 = 0) :
    DivBy f (fun _ x y => delta x y ^ 2) := by
  have l := dropDelta h.poly z (fun t x => by rw [h.sym,z]) (fun t x => by
    simpa only [sub_zero] using (h.mirror t x 0).trans (z t x))
  obtain ⟨q,p,e⟩ := l.quot
  have s (t x y : ℂ) : q t y x + q t x y = 0 := by
    refine cancel3 l.poly (by norm_num [delta]) (f:=fun a b c => q a c b + q a b c)
      (fun _ _ _ a b c => (p _ _ _ a c b).add (p _ _ _ a b c)) ?_ t x y
    intro a b c
    have u := h.sym a b c
    rw [e,e] at u
    unfold delta at u ⊢
    linear_combination -u
  have m (t x y : ℂ) : q t x (x-y) - q t x y = 0 := by
    refine cancel3 l.poly (by norm_num [delta]) (f:=fun a b c => q a b (b-c) - q a b c)
      (fun _ _ _ a b c => (p _ _ _ a b (b.sub c)).sub (p _ _ _ a b c)) ?_ t x y
    intro a b c
    have u := h.mirror a b c
    rw [e,e] at u
    unfold delta at u ⊢
    simp only [sub_sub_cancel] at u
    linear_combination u
  have diag (t x : ℂ) : q t x x = 0 := by linear_combination s t x x / 2
  have a (t x : ℂ) : q t x 0 = 0 := by
    have u := m t x 0
    rw [sub_zero,diag] at u
    linear_combination -u
  have b (t x : ℂ) : q t 0 x = 0 := by simpa only [a,add_zero] using s t x 0
  obtain ⟨r,pr,k⟩ := (dropDelta p a b diag).quot
  exact ⟨fun _ _ _ t x y => (l.poly _ _ _ t x y).pow 2,r,pr,fun t x y => by
    rw [e,k,pow_two,mul_assoc]⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.dropT
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.dropV
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
