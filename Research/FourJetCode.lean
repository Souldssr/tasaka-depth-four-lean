import FourJetRaw

/-! Sixteen readings on the columns T^i U^(k-i), T^i V U^(k-i-3),
and V^2 U^(k-6), always with k=n+9. All extrapolation is by finite differences. -/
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

def scale : ℤ := 1135134000

def packed (i j c n : ℕ) : ℤ := test (source 0 (mode i j n)) 1 c radix

def certify (i j c s : ℕ) (a : List ℤ) : Bool :=
  decide (c ≤ 5 ∧ i+3*j ≤ 9 ∧ a.length ≤ 16 ∧ 12 ≤ s ∧ s ≤ 24 ∧ Even s) &&
    every (fun n => scale*digit (packed i j c n) (2*n+s) ==
      horner a (n:ℤ)) 16

theorem certify_sound {c s : ℕ} {a : List ℤ} (h : certify i j c s a = true) (n : ℕ) :
    (scale:ℂ)*scan (probe i j c) s n = horner a (n:ℂ) := by
  rw [certify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨cl,d,l,b,u,v⟩,h⟩ := h
  have a' : Cap 15 (horner a) := horner_cap a l
  have r := slope_probe i j d c
  have f (m : ℕ) : diff (fun n => (scale:ℂ)*scan (probe i j c) s n) 16 m =
      diff (fun n => horner a (n:ℂ)) 16 m := by
    have e (d y : ℕ) : diff (fun n => (scale:ℂ)*scan (probe i j c) s n) d y =
        (scale:ℂ)*diff (scan (probe i j c) s) d y := by
      induction d generalizing y with
      | zero => rfl
      | succ d ih => simp only [diff,ih,mul_sub]
    rw [e,scan_sixteen r b,mul_zero]
    exact (diff_poly a' _).symm
  refine propagate f ?_ n
  intro k t
  have x : scale*digit (packed i j c k) (2*k+s) = horner a (k:ℤ) := eq_of_beq (get_every h t)
  have e := congrArg (Int.cast (R:=ℂ)) x
  rw [Int.cast_mul,horner_cast,Int.cast_natCast] at e
  rw [read_raw d t cl]
  exact e

def mi (a : ℕ) := if a = 15 then 0 else (a+1)/2 - (if a=0 then 0 else (a+1)%2)
def vj (a : ℕ) := if a = 15 then 2 else if a=0 then 0 else (a+1)%2
def level (l : ℕ) := if l < 1 then 1 else if l < 2 then 2 else if l < 4 then 3
  else if l < 6 then 4 else if l < 9 then 5 else if l < 12 then 6 else 7
def order (l : ℕ) := 26 - 2*level l
def point (l : ℕ) := if l < 2 then 2 else if l < 6 then 2+l%2
  else if l < 12 then 2+l%3 else l-10

theorem limits (l : ℕ) : 12 ≤ order l := by
  unfold order level
  split_ifs <;> omega

theorem size (j : ℕ) (l : j < 16) : mi j+3*vj j ≤ 9 ∧ mi j+vj j ≤ 7 := by
  unfold mi vj
  split_ifs <;> omega

abbrev Table := ℕ → ℕ → List ℤ
def ok (A : ℕ → List ℤ) (l : ℕ) : Bool :=
  every (fun a => certify (mi a) (vj a) (point l) (order l) (A a)) 16

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.certify_sound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.limits
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.size
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
