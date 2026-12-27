import FourWallPowers

/-! At D ≥ 63 n it suffices that 120 n b and 316 n (c-b) both
dominate the height. The inequalities are uniform in the polynomial. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

variable {n : ℕ}

theorem inner (w : Sector b c r L) (s : 1 ≤ n) (u : 63*n ≤ m)
    (j : L ≤ 316*(n:ℝ)*(c-b)) (t : 3*(c-b) ≤ b+c) : cost m b c L < 1 := by
  obtain ⟨i,h,k,l⟩ := w.radii
  have g := sub_pos.mpr w.gap
  have p := w.pos
  have d := w.level.2
  have q : L ≤ 76*b := by linarith
  have v : 12*(b+c)/(c-b) ≤ 158*(n:ℝ) := by
    rw [div_le_iff₀ g]
    linarith only [w.level.1,j]
  have x : ((L-10*b)/L)^m ≤ ((33/38:ℝ)^63)^n := by
    rw [← pow_mul]
    exact fixed (div_nonneg i.le l.le) ((div_le_iff₀ l).mpr (by linarith)) (by norm_num) u
  have y : ((L-3*b)/L)^m ≤ (73/76:ℝ)^63 :=
    fixed (div_nonneg h.le l.le) ((div_le_iff₀ l).mpr (by linarith)) (by norm_num) (by omega)
  have e : ((L-(c-b))/L)^m ≤ (316/(316+1):ℝ)^63 :=
    blocks (div_nonneg k.le l.le) ((div_le_one l).mpr (by linarith))
      (advance l k.le g.le (by norm_num) (by norm_num) (by linarith only [j])) u
  have r := mul_le_mul v x (pow_nonneg (div_nonneg i.le l.le) _) (by positivity)
  have a := absorb (by norm_num : (0:ℝ) ≤ (33/38)^63) (by norm_num) s
  unfold cost
  have z : 158*(33/38:ℝ)^63 + 2*(73/76:ℝ)^63 + (316/(316+1):ℝ)^63 < 1 := by norm_num
  linarith only [r,a,y,e,z]

theorem outer (w : Sector b c r L) (s : 1 ≤ n) (u : 63*n ≤ m)
    (j : L ≤ 120*(n:ℝ)*b) (t : b+c ≤ 3*(c-b)) : cost m b c L < 1 := by
  obtain ⟨i,h,k,l⟩ := w.radii
  have g := sub_pos.mpr w.gap
  have p := w.pos
  have d := w.level.2
  have q : L ≤ 76*(c-b) := by linarith
  have v : 12*(b+c)/(c-b) ≤ 36 := by
    rw [div_le_iff₀ g]
    linarith
  have a : (L-(c-b))/L ≤ 75/76 := (div_le_iff₀ l).mpr (by linarith)
  unfold cost
  rcases eq_or_lt_of_le s with e|e
  · subst n
    norm_num at j
    have x : ((L-10*b)/L)^m ≤ (11/12:ℝ)^63 :=
      fixed (div_nonneg i.le l.le) ((div_le_iff₀ l).mpr (by linarith)) (by norm_num) (by omega)
    have y : ((L-3*b)/L)^m ≤ (39/40:ℝ)^63 :=
      fixed (div_nonneg h.le l.le) ((div_le_iff₀ l).mpr (by linarith)) (by norm_num) (by omega)
    have r := mul_le_mul v x (pow_nonneg (div_nonneg i.le l.le) _) (by norm_num)
    have z := fixed (div_nonneg k.le l.le) a (by norm_num) (by omega : 63 ≤ m)
    have bnd : 36*(11/12:ℝ)^63 + 2*(39/40:ℝ)^63 + (75/76:ℝ)^63 < 1 := by norm_num
    linarith only [r,y,z,bnd]
  have x : ((L-10*b)/L)^m ≤ (120/(120+10):ℝ)^63 :=
    blocks (div_nonneg i.le l.le) ((div_le_one l).mpr (by linarith))
      (advance l i.le (by positivity) (by norm_num) (by norm_num) (by linarith only [j])) u
  have y : ((L-3*b)/L)^m ≤ (120/(120+3):ℝ)^63 :=
    blocks (div_nonneg h.le l.le) ((div_le_one l).mpr (by linarith))
      (advance l h.le (by positivity) (by norm_num) (by norm_num) (by linarith only [j])) u
  have r := mul_le_mul v x (pow_nonneg (div_nonneg i.le l.le) _) (by norm_num)
  have z := fixed (div_nonneg k.le l.le) a (by norm_num) (by omega : 126 ≤ m)
  have bnd : 36*(120/(120+10):ℝ)^63 + 2*(120/(120+3):ℝ)^63 + (75/76:ℝ)^126 < 1 := by norm_num
  linarith only [r,y,z,bnd]

theorem uniform (h : Leader f) (p : Scale m f) (z : Peak f M) (w : Sector b c r L)
    (s : 1 ≤ n) (u : 63*n ≤ m) (i : L ≤ 120*(n:ℝ)*b) (j : L ≤ 316*(n:ℝ)*(c-b)) :
    ‖f ((1+r)/2:ℝ) r (-1)‖ < height ((1+r)/2) r (-1)^m*M := by
  apply exclude h p z w
  rcases le_total (3*(c-b)) (b+c) with t|t
  · exact inner w s u j t
  exact outer w s u i t

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.inner
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.outer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.uniform
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
