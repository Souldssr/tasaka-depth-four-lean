import FourLayerQuadrature
import FourLayerColumn
import FourLayerSequence

/-! Interpolate in d at eight consecutive parameters. The difference law
then supplies the polynomial identity at every parameter. -/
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

def horner {R : Type} [CommRing R] (a : List ℤ) (z : R) : R :=
  a.foldr (fun n r => n + z*r) 0

theorem horner_cap (a : List ℤ) (h : a.length ≤ n+1) : Cap n (horner a) := by
  induction n generalizing a with
  | zero =>
    rcases a with _|⟨c,_|⟨b,a⟩⟩
    · exact Cap.const _ _
    · change Cap 0 (fun z : ℂ => (c:ℂ) + z*0)
      simp only [mul_zero,add_zero]
      exact Cap.const _ _
    simp at h
  | succ n ih =>
    cases a with
    | nil => exact Cap.const _ _
    | cons b a =>
      have w := Cap.id.mul (ih a (by simpa using h))
      rw [Nat.one_add] at w
      exact (Cap.const _ b).add w

theorem horner_cast (a : List ℤ) (n : ℤ) :
    ((horner a n : ℤ) : ℂ) = horner a (n:ℂ) := by
  induction a with
  | nil => exact Int.cast_zero
  | cons b a ih =>
    change ((b+n*horner a n : ℤ) : ℂ) = (b:ℂ)+n*horner a (n:ℂ)
    rw [Int.cast_add,Int.cast_mul,ih]

def raw (i c n d : ℕ) : ℤ :=
  Probe.entry 0 ⟨i,3-i+n,0⟩ ⟨1,c,d⟩

theorem raw_cast (i c n d : ℕ) : (raw i c n d : ℂ) = probe i c n d := by
  unfold raw
  rw [cast_entry]
  simp only [probe,col,Int.cast_one,Int.cast_natCast]

def certify (i c s : ℕ) (w : ℕ → ℕ → ℤ) (a : List ℤ) : Bool :=
  decide (a.length ≤ 8 ∧ 8 ≤ s ∧ s ≤ 12 ∧ Even s) &&
    every (fun n => 5*zsum (fun d => w (2*n+s) d * raw i c n d) 30 ==
      denom * horner a (n:ℤ)) 8

theorem certify_sound {c s : ℕ} {a : List ℤ} {w : ℕ → ℕ → ℤ}
    (h : certify i c s w a = true)
    (v : every (fun j => valid (w (8+2*j)) (8+2*j)) 10 = true) (n : ℕ) :
    5*scan (probe i c) s n = horner a (n:ℂ) := by
  rw [certify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨l,b,u,⟨j,r⟩⟩,h⟩ := h
  have a' : Cap 7 (horner a) := horner_cap a l
  have f (m : ℕ) : diff (fun n => 5*scan (probe i c) s n) 8 m =
      diff (fun n => horner a (n:ℂ)) 8 m := by
    have e (d y : ℕ) : diff (fun n => 5*scan (probe i c) s n) d y =
        5*diff (scan (probe i c) s) d y := by
      induction d generalizing y with
      | zero => rfl
      | succ d ih => simp only [diff,ih,mul_sub]
    rw [e,scan_eight (slope_probe i c) b,mul_zero]
    exact (diff_poly a' _).symm
  refine propagate f ?_ n
  intro k t
  have x : 5*zsum (fun d => w (2*k+s) d * raw i c k d) 30 =
      denom*horner a (k:ℤ) := eq_of_beq (get_every h t)
  have e := congrArg (Int.cast (R:=ℂ)) x
  simp only [Int.cast_mul,Int.cast_ofNat,zsum_eq,raw_cast,horner_cast,Int.cast_natCast] at e
  have q := get_every v (i:=k+j-4) (by omega)
  rw [show 8+2*(k+j-4)=2*k+s by omega] at q
  have y := slope_probe i c 0 k
  have p : Cap 29 (probe i c k) := y.mono (by omega)
  rw [← weighted_read q (by omega) p] at e
  apply mul_left_cancel₀ (show (denom:ℂ) ≠ 0 by norm_num [denom])
  rw [mul_left_comm]
  exact e

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.certify_sound
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
