import BrownPolar
import BrownDecompose

/- Dual action of the nested bracket on a pure power. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {d : ℕ} {q : Q3} {l : Dual ℚ Tri}

theorem turn_radical (d : ℕ) (x y z : ℚ) :
    turn (radical d x y z) = radical d (-z) (x-z) (y-z) := by
  funext a b c
  simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,radical,Rat.cast_neg,Rat.cast_sub]
  congr 1
  ring

theorem skip_radical (d : ℕ) (x y z : ℚ) :
    skip (radical d x y z) = radical d (x-z) (-z) (y-z) := by
  funext a b c
  simp only [skip,LinearMap.coe_mk,AddHom.coe_mk,radical,Rat.cast_neg,Rat.cast_sub]
  congr 1
  ring

theorem altSides_radical (d : ℕ) (x y z : ℚ) :
    altSides (radical d x y z) =
      radical d x y z - radical d x z y +
        (radical d x (-z) (y-z) - radical d x (-y) (z-y)) +
        (radical d x (z-y) (-y) - radical d x (y-z) (-z)) := by
  funext a b c
  simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.sub_apply,radical,
    Rat.cast_neg,Rat.cast_sub]
  ring_nf

theorem polar_sum (e : polar d l = q) (hq : Quad q) (x y z : ℚ) :
    l (orbitSum (radical d x y z)) = 4 * q x y z := by
  have a (u v w : ℚ) : l (radical d u v w) = q u v w := by rw [← e]; rfl
  have b (u v w : ℚ) : q (-w) (u-w) (v-w) = q u v w := by
    rw [hq.rot]
    congr 1 <;> ring
  simp only [orbitSum,LinearMap.add_apply,comp_apply,id_apply,turn_radical,map_add,a,b]
  ring

theorem polar_diff (e : polar d l = q) (hq : Quad q) (x y z : ℚ) :
    l (orbitDiff (radical d x y z)) = 4 * (q x y z - q x z y) := by
  have a : q (x-z) (-z) (y-z) = q x z y := by
    rw [← hq.pivot (x-z) (-z) (y-z),← hq.neg x z y]
    congr 1 <;> ring
  rw [orbitDiff,LinearMap.sub_apply,comp_apply,skip_radical,map_sub,
    polar_sum e hq,polar_sum e hq,a,mul_sub]

theorem polar_nested (e : polar d l = q) (hq : Quad q) (x y z : ℚ) :
    l (nested (radical d x y z)) = 8 * cycQ q x y z := by
  rw [nested,comp_apply,altSides_radical]
  simp only [map_add,map_sub,polar_diff e hq,cycQ]
  ring

end
end BrownThree
