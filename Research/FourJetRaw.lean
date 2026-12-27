import FourJetBound
import FourJetDigit

/-! Uniformly bound all 48 summands and read a requested coefficient
without assuming a sign pattern for the polynomial. -/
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

variable {d : Mode}

theorem block (l : d.degree ≤ 24) (t p x : ℤ) (a : |t| ≤ 8) (b : |p| ≤ 1)
    (c : |x| ≤ 5) :
    Pack (four (source 0 d) t p x radix)
      (fun y => four (source 0 d) (t:ℂ) p x y) (2^255) := by
  have u := (Pack.cn t).mono a
  have v := (Pack.cn p).mono b
  have w := (Pack.cn x).mono c
  have h := (w.sub v).mono (show (5:ℤ)+1 ≤ 8 by decide)
  have h' := (w.add v).mono (show (5:ℤ)+1 ≤ 8 by decide)
  have r : (1:ℤ)+1 ≤ 8 := by decide
  exact ((((source_bound u h ((Pack.id.sub v).mono r) l).add
    (source_bound u h ((Pack.id.neg.sub v).mono r) l)).add
    (source_bound u h' ((Pack.id.add v).mono r) l)).add
    (source_bound u h' ((Pack.id.neg.add v).mono r) l)).mono (by decide +kernel)

theorem pair (l : d.degree ≤ 24) (b c p x : ℤ) (a : |b|+|c| ≤ 8) (e : |p| ≤ 1)
    (w : |x| ≤ 5) :
    Pack (eight (source 0 d) b c p x radix)
      (fun y => eight (source 0 d) (b:ℂ) c p x y) (2^260) := by
  have s := (abs_add_le b c).trans a
  have v : |b-c| ≤ 8 := by simpa only [sub_eq_add_neg,abs_neg] using
    (abs_add_le b (-c)).trans (by rwa [abs_neg] : |b|+|-c| ≤ 8)
  have m := ((Pack.cn (b+c)).mono s).mul (block l (b-c) p x v e w)
  have n := ((Pack.cn (b-c)).mono v).mul (block l (b+c) p x s e w)
  simp only [Int.cast_add,Int.cast_sub] at m n
  exact (m.add n).mono (by decide +kernel)

theorem probe_bound (l : d.degree ≤ 24) {c : ℤ} (b : |c| ≤ 5) :
    Pack (test (source 0 d) 1 c radix) (fun y => test (source 0 d) 1 (c:ℂ) y) (2^264) := by
  have u := pair l 1 0 0 c (by decide) (by decide) b
  have v := pair l c 0 0 1 (by rw [abs_zero]; omega) (by decide) (by decide)
  have w := pair l 1 0 1 c (by decide) (by decide) b
  have z := pair l c 0 1 c (by rw [abs_zero]; omega) (by decide) b
  have e := pair l 1 c 0 1 (by rw [abs_one]; omega) (by decide) (by decide)
  have f := pair l 1 c 0 c (by rw [abs_one]; omega) (by decide) b
  simp only [Int.cast_zero,Int.cast_one] at u v w z e f
  exact (((((u.add v).sub w).add z).add e).sub f).mono (by decide +kernel)

theorem read_raw (l : i+3*j ≤ 9) (v : n < 16) {c : ℕ} (b : c ≤ 5) (s : ℕ) :
    scan (probe i j c) s n =
      (digit (test (source 0 (mode i j n)) 1 c radix) (2*n+s) : ℂ) := by
  have w := probe_bound (d:=mode i j n) (by simp only [Mode.degree,mode]; omega)
    (c:=(c:ℤ)) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
  rw [Int.cast_natCast] at w
  exact digit_eq w (by decide +kernel) _

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.probe_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.read_raw
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
