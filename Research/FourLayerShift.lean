import FourLayerNext
import FourLayerTaylor

/-! The first two centered powers give one linear and one cubic shift
in the coefficient at 2*k+6. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

def left (k : ℕ) (g : Tri) :=
  ((2:ℂ)*k+7) * (entry g 0 1 - (k:ℂ)*(k+1)/2*entry g 0 0 +
    (3/4*k-3)*entry g 0 0)
def right (k : ℕ) (g : Tri) := ((2:ℂ)*k+7) * (entry g 1 0 - 2*entry g 0 0)
def cubic (k : ℕ) (g : Tri) :=
  ((2:ℂ)*k+7)*(2*k+8)*(2*k+9)/6*entry g 0 0

def move (a b c t x z : ℂ) :=
  rim t x * ((x^2*a+t^2*b)*(z-x/2)+c*(z-x/2)^3)

def pairMove (a b c t p x : ℂ) :=
  2*move a b c t (x-p) (-p) + 2*move a b c t (x+p) p

theorem shifted (p : Grade k g) (e : 1 ≤ k) (t x z : ℂ) :
    extract (2*k+6) (fun d => dress g t x (d+z)) =
      move (left k g) (right k g) (cubic k g) t x z := by
  have y := (frame_dress p.poly).mpr p.toInvariant
  have w := read_two (n:=2*k+6) (show Even (2*k+6) from ⟨k+3,by omega⟩)
    (y.mirror t x) (next_head p e t x) z
  rw [w]
  simp only [move,top1,top0,correction,left,right,cubic,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem read_pair (p : Grade k g) (e : 1 ≤ k) (t x z : ℂ) :
    extract (2*k+6) (fun d => dress g t x (d+z)+dress g t x (-d+z)) =
      2*move (left k g) (right k g) (cubic k g) t x z := by
  have y := (frame_dress p.poly).mpr p.toInvariant
  have l : Poly1 (fun d => dress g t x (d+z)) := on_line y.poly (cn1 t) (cn1 x) (by simpa only [add_comm z] using shift1 z)
  rw [read_plus,opposite_read l,(show Even (2*k+6) from ⟨k+3,by omega⟩).neg_one_pow,
    mul_one,shifted p e,two_mul]

theorem pair_read (p : Grade k g) (e : 1 ≤ k) (t z x : ℂ) :
    extract (2*k+6) (fun d => four (dress g) t z x d) =
      pairMove (left k g) (right k g) (cubic k g) t z x := by
  have a (d : ℂ) : four (dress g) t z x d =
      (dress g t (x-z) (d-z)+dress g t (x-z) (-d-z)) +
      (dress g t (x+z) (d+z)+dress g t (x+z) (-d+z)) := add_assoc _ _ _
  simp only [a,sub_eq_add_neg _ z]
  rw [read_plus,read_pair p e,read_pair p e,pairMove,sub_eq_add_neg x z]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.shifted
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.pair_read
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
