import FourLayerWeights
import FourLayerCode

/-! Verified polynomial responses in the parameter n=k-3. The first
two rows read the coefficients at 2*k+6 and 2*k+4. -/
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

def p00 : List ℤ := [561600, 211200, 31680, 1920]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve00 (n : ℕ) :
    5*scan (probe 0 2) 12 n = horner p00 (n:ℂ) :=
  certify_sound (i:=0) (c:=2) (s:=12) (a:=p00)
    (by decide +kernel) weights_ok n

def p01 : List ℤ := [74880, 11520]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve01 (n : ℕ) :
    5*scan (probe 1 2) 12 n = horner p01 (n:ℂ) :=
  certify_sound (i:=1) (c:=2) (s:=12) (a:=p01)
    (by decide +kernel) weights_ok n

def p02 : List ℤ := []

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve02 (n : ℕ) :
    5*scan (probe 2 2) 12 n = horner p02 (n:ℂ) :=
  certify_sound (i:=2) (c:=2) (s:=12) (a:=p02)
    (by decide +kernel) weights_ok n

def p03 : List ℤ := []

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve03 (n : ℕ) :
    5*scan (probe 3 2) 12 n = horner p03 (n:ℂ) :=
  certify_sound (i:=3) (c:=2) (s:=12) (a:=p03)
    (by decide +kernel) weights_ok n

def p10 : List ℤ := [5227200, 5295840, 1840800, 333600, 31200, 960]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve10 (n : ℕ) :
    5*scan (probe 0 2) 10 n = horner p10 (n:ℂ) :=
  certify_sound (i:=0) (c:=2) (s:=10) (a:=p10)
    (by decide +kernel) weights_ok n

def p11 : List ℤ := [2851200, 1838400, 345600, 19200]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve11 (n : ℕ) :
    5*scan (probe 1 2) 10 n = horner p11 (n:ℂ) :=
  certify_sound (i:=1) (c:=2) (s:=10) (a:=p11)
    (by decide +kernel) weights_ok n

def p12 : List ℤ := [633600, 115200]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve12 (n : ℕ) :
    5*scan (probe 2 2) 10 n = horner p12 (n:ℂ) :=
  certify_sound (i:=2) (c:=2) (s:=10) (a:=p12)
    (by decide +kernel) weights_ok n

def p13 : List ℤ := []

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve13 (n : ℕ) :
    5*scan (probe 3 2) 10 n = horner p13 (n:ℂ) :=
  certify_sound (i:=3) (c:=2) (s:=10) (a:=p13)
    (by decide +kernel) weights_ok n

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve00
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve01
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve02
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve03
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve10
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve11
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve13
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
