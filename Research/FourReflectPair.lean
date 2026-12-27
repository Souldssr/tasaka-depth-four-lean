import FourReflectLeading

/-! The leading equation involves only the symmetric sum.
The weighted second difference on one side has two extra zeros. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {H S E : Binary}

def Biform (F : Binary) : Prop :=
  ∀ {a b : Four}, Poly a → Poly b → Poly (fun v => F (a v) (b v))

def Axis (n : ℕ) (F : Binary) : Prop :=
  ∃ G, Biform G ∧ ∀ t x, F t x = t^n * G t x

theorem Biform.line (p : Biform H) (x : ℂ) : Poly1 (fun t => H t x) :=
  on_line (f:=fun t x _ => H t x) (fun _ _ _ i l _ => p i l) var1 (cn1 x) (cn1 0)

theorem Biform.split (p : Biform H) (e : ∀ x, H 0 x = 0) : Axis 1 H := by
  obtain ⟨F,b,c⟩ := split_axis (f:=fun t x _ => H t x) (fun _ _ _ i l _ => p i l)
    (fun x _ => e x)
  exact ⟨fun t x => F t x 0,fun {_ _} u v => b _ _ _ u v (.cn 0),
    fun t x => by simpa only [pow_one] using c t x 0⟩

def paired (H : Binary) (t x : ℂ) := H t x + H x t

def normal (S : Binary) (t x : ℂ) := S x (x+t)

def weighted (F : Binary) (t x : ℂ) :=
  x*((x+t)*F (-t) x + (x-t)*F t x)

theorem pair_eq (z : ∀ b c, equation H b c = 0) (odd : ∀ b c, H (-b) c = -H b c)
    (t x : ℂ) : weighted (normal (paired H)) t x =
      t*((x+t)*paired H t (x-t)+(x-t)*paired H t (x+t)-2*x*paired H t x) := by
  have a := z t x
  simp only [weighted,normal,paired,equation,mix,show t-x = -(x-t) by ring,
    add_comm t x,odd,← sub_eq_add_neg] at a ⊢
  linear_combination a

theorem twice (p : Biform E) :
    Axis 2 (fun t x => (x+t)*E t (x-t)+(x-t)*E t (x+t)-2*x*E t x) := by
  have h : Poly3 (fun y t x => E t (x+y) - E t x) :=
    fun _ _ _ a b c => (p b (c.add a)).sub (p b c)
  obtain ⟨F,a,e⟩ := split_axis h (by simp)
  have s : Biform (fun t x => F t t x - F (-t) t x) :=
    fun {_ _} i j => (a _ _ _ i i j).sub (a _ _ _ i.neg i j)
  obtain ⟨L,b,u⟩ := s.split (by simp)
  refine ⟨fun t x => x*L t x - (F (-t) t x + F t t x),?_,?_⟩
  · exact fun {_ _} i j => (j.mul (b i j)).sub
      ((a _ _ _ i.neg i j).add (a _ _ _ i i j))
  intro t x
  have v := e (-t) t x
  have w := e t t x
  have k := u t x
  simp only [← sub_eq_add_neg,pow_one] at v w k
  linear_combination (x+t)*v + (x-t)*w + t*x*k

theorem weighted_axis (z : ∀ b c, equation H b c = 0)
    (odd : ∀ b c, H (-b) c = -H b c) (a : Axis q (paired H)) :
    Axis (q+3) (weighted (normal (paired H))) := by
  obtain ⟨E,p,e⟩ := a
  obtain ⟨L,b,u⟩ := twice p
  refine ⟨L,b,fun t x => ?_⟩
  rw [pair_eq z odd,e,e,e,pow_add]
  have s := u t x
  dsimp only at s
  linear_combination t*t^q*s

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.pair_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.weighted_axis
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
