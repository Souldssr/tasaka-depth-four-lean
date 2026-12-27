import FourJetPack

/-! A common l1 bound from the factored shell and the weighted degree.
The bound applies only to the fixed interpolation seeds 0 ≤ n < 16. -/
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

variable {d : Mode} {t x y : ℤ} {T X Y : ℂ → ℂ}

theorem wave_bound (a : Pack t T 8) (b : Pack x X 8) (c : Pack y Y 8)
    (l : d.degree ≤ 24) :
    Pack (wave 0 d t x y) (fun z => wave 0 d (T z) (X z) (Y z)) (256^24) := by
  have u := (((b.pow 2).sub (b.mul c)).add (c.pow 2)).mono (by norm_num :
    (8:ℤ)^2+8*8+8^2 ≤ 256)
  have v := ((((b.mul c).mul (b.sub c)).pow 2)).mono
    (show (8*8*(8+8):ℤ)^2 ≤ 256^3 by norm_num)
  have r := (a.pow 2).mono (show (8:ℤ)^2 ≤ 256 by norm_num)
  simp only [wave,pow_zero,one_mul]
  apply (((r.pow d.t).mul (u.pow d.u)).mul (v.pow d.v)).mono
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) l

theorem source_bound (a : Pack t T 8) (b : Pack x X 8) (c : Pack y Y 8)
    (l : d.degree ≤ 24) :
    Pack (source 0 d t x y) (fun z => source 0 d (T z) (X z) (Y z)) (2^252) := by
  have two : Pack 2 (fun _ => 2) 2 := by simpa using Pack.cn 2
  have f := (((((b.mul c).mul (b.sub c)).mul (b.add c)).mul
    ((two.mul b).sub c)).mul (b.sub (two.mul c)))
  have r := ((a.mul ((a.pow 2).sub (b.pow 2))).mul
    ((a.pow 2).sub (c.pow 2))).mul ((a.pow 2).sub ((b.sub c).pow 2))
  exact ((f.mul r).mul (wave_bound a b c l)).mono (by norm_num)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.wave_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.source_bound
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
