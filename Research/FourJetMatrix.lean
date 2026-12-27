import FourJetRowsA
import FourJetRowsB
import FourJetRowsC
import FourJetRowsD
import FourJetTriangle

/-! The universal coefficient matrix for the first eight layers. -/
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

namespace Jet

def matrix : Table
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | 9 => row9
  | 10 => row10
  | 11 => row11
  | 12 => row12
  | 13 => row13
  | 14 => row14
  | 15 => row15
  | _ => fun _ => []

theorem matrix_ok (l : ℕ) (h : l < 16) : ok (matrix l) l = true := by
  interval_cases l
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15

theorem interpret (l a : ℕ) (b : l < 16) (c : a < 16) (n : ℕ) :
    (scale:ℂ)*scan (probe (mi a) (vj a) (point l)) (order l) n =
      horner (matrix l a) (n:ℂ) :=
  certify_sound (get_every (matrix_ok l b) c) n

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.matrix_ok
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.interpret
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
