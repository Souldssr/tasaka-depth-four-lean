import FourJetMatrix

/-! Polynomial row combinations. The kernel checks all required cancellations
and positivity of the pivot without a numerical approximation. -/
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

def comb1 : Vec
  | 0 => [1]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot1 : check matrix comb1 1 = true := by
  decide +kernel

def comb3 : Vec
  | 1 => [1]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot3 : check matrix comb3 3 = true := by
  decide +kernel

def comb5 : Vec
  | 2 => [-962]
  | 3 => [17]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot5 : check matrix comb5 5 = true := by
  decide +kernel

def comb6 : Vec
  | 2 => [1]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot6 : check matrix comb6 6 = true := by
  decide +kernel

def comb7 : Vec
  | 4 => [-1142]
  | 5 => [11]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot7 : check matrix comb7 7 = true := by
  decide +kernel

def comb8 : Vec
  | 4 => [1]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot8 : check matrix comb8 8 = true := by
  decide +kernel

def comb9 : Vec
  | 6 => [20342]
  | 7 => [-107]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot9 : check matrix comb9 9 = true := by
  decide +kernel

def comb10 : Vec
  | 6 => [1]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot10 : check matrix comb10 10 = true := by
  decide +kernel

def comb11 : Vec
  | 9 => [736898]
  | 10 => [-2129]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot11 : check matrix comb11 11 = true := by
  decide +kernel

def comb12 : Vec
  | 9 => [1]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot12 : check matrix comb12 12 = true := by
  decide +kernel

def comb13 : Vec
  | 12 => [11147582]
  | 13 => [-17807]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot13 : check matrix comb13 13 = true := by
  decide +kernel

def comb14 : Vec
  | 12 => [1]
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem pivot14 : check matrix comb14 14 = true := by
  decide +kernel

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot1
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot3
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot5
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot6
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot7
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot8
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot9
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot10
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot11
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot13
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot14
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
