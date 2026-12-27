import FourLayerWeights
import FourLayerCode

/-! The two independent readings at order 2*k+2 come from (1,2) and (1,3). -/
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

def p20 : List ℤ := [4786560, 23309520, 16938936, 5576032, 1178400, 156160, 9384, 208]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve20 (n : ℕ) :
    5*scan (probe 0 2) 8 n = horner p20 (n:ℂ) :=
  certify_sound (i:=0) (c:=2) (s:=8) (a:=p20) (w:=coeffW)
    (by decide +kernel) weights_ok n

def p21 : List ℤ := [-3093120, 7845504, 7047360, 1956000, 208800, 6336]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve21 (n : ℕ) :
    5*scan (probe 1 2) 8 n = horner p21 (n:ℂ) :=
  certify_sound (i:=1) (c:=2) (s:=8) (a:=p21) (w:=coeffW)
    (by decide +kernel) weights_ok n

def p22 : List ℤ := [4656960, 9251520, 2482560, 145920]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve22 (n : ℕ) :
    5*scan (probe 2 2) 8 n = horner p22 (n:ℂ) :=
  certify_sound (i:=2) (c:=2) (s:=8) (a:=p22) (w:=coeffW)
    (by decide +kernel) weights_ok n

def p23 : List ℤ := [4717440, 1048320]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve23 (n : ℕ) :
    5*scan (probe 3 2) 8 n = horner p23 (n:ℂ) :=
  certify_sound (i:=3) (c:=2) (s:=8) (a:=p23) (w:=coeffW)
    (by decide +kernel) weights_ok n

def p30 : List ℤ := [63452160, 1223320320, 966381696, 332516352, 72662400, 9788160, 589824, 12288]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve30 (n : ℕ) :
    5*scan (probe 0 3) 8 n = horner p30 (n:ℂ) :=
  certify_sound (i:=0) (c:=3) (s:=8) (a:=p30) (w:=coeffW)
    (by decide +kernel) weights_ok n

def p31 : List ℤ := [-147640320, 602780544, 498144960, 133920000, 14068800, 429696]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve31 (n : ℕ) :
    5*scan (probe 1 3) 8 n = horner p31 (n:ℂ) :=
  certify_sound (i:=1) (c:=3) (s:=8) (a:=p31) (w:=coeffW)
    (by decide +kernel) weights_ok n

def p32 : List ℤ := [367234560, 595134720, 155900160, 9285120]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve32 (n : ℕ) :
    5*scan (probe 2 3) 8 n = horner p32 (n:ℂ) :=
  certify_sound (i:=2) (c:=3) (s:=8) (a:=p32) (w:=coeffW)
    (by decide +kernel) weights_ok n

def p33 : List ℤ := [278691840, 61931520]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve33 (n : ℕ) :
    5*scan (probe 3 3) 8 n = horner p33 (n:ℂ) :=
  certify_sound (i:=3) (c:=3) (s:=8) (a:=p33) (w:=coeffW)
    (by decide +kernel) weights_ok n

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve20
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve21
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve22
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve23
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve30
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve31
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve32
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve33
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
