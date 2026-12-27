import FourCheck

/-!
# Integer tests for the Poisson kernel

The variable r is the squared chord length, scaled by trig.
The variable c encodes trig * (1 + cos θ).
-/
namespace TasakaFour.Finite

def cosLo (k : Nat) := cosGuess k - 10
def cosHi (k : Nat) := min (2*trig) (cosGuess k + 10)
def rmin (j : Nat) := 4*trig - 2*cosHi (dist j - 1)
def rmax (j : Nat) := min trig (4*trig - 2*cosLo (dist j + 1))
def angleL (j m : Nat) := cosLo (min 60 (arcDist j m + 2))
def angleH (j m : Nat) := cosHi (arcDist j m - 2)
def left (p _c r : Nat) := p * (trig+r)^2 + scale*r^2
def right (p c r : Nat) := 2*p*r*c + scale*trig^2

def minorTest (p c l u : Nat) : Bool :=
  decide (left p c l ≤ right p c l) && decide (left p c u ≤ right p c u)
def majorTest (p c l u : Nat) : Bool :=
  (decide (p*c ≤ (p+scale)*l+p*trig) && decide (right p c l ≤ left p c l)) ||
  (decide ((p+scale)*u+p*trig ≤ p*c) && decide (right p c u ≤ left p c u)) ||
  decide (scale^2*trig^2 + p^2*c^2 ≤ 2*p^2*c*trig)

def kernelTest (j m : Nat) : Bool :=
  minorTest (60*lower j m) (angleL j m) (rmin j) (rmax j) &&
  (decide (dist j < 18) || decide (arcDist j m ≤ 2) ||
    majorTest (60*upper j m) (angleH j m) (rmin j) (rmax j))

def poleTest (j : Nat) : Bool :=
  decide (20 < dist j) ||
  (decide (rmax j * 128^(radiusExponent j) ≤ trig*127^(radiusExponent j)) &&
    forallN (kernelTest j) 60)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem kernel_checked : forallN poleTest 60 = true := by decide +kernel

end TasakaFour.Finite
