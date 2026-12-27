import FourJetOrigin

/-! Every coefficient array gives a homogeneous invariant polynomial. Each reading is a coefficient of the six-term test even for a nonsolution. -/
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

theorem mode_grade (d : Mode) (z : ℂ) : Grade d.degree (mono d z) := by
  have e : mono d z = fun t x y =>
      t^(2*d.t) * basic d.u z t x y * delta x y^(2*d.v) := by
    funext t x y
    simp only [mono,wave,pow_zero,one_mul,basic,delta,pow_mul]
    ring
  have v := grade_power d.t
  have b := gradeBasic d.u z
  have w := grade_delta d.v
  rw [e]
  refine ⟨⟨fun _ _ _ i j l =>
    ((i.pow _).mul (b.poly _ _ _ i j l)).mul (w.poly _ _ _ i j l),?_,?_,?_,?_⟩,?_⟩
  · intro t x y; rw [v.even t x y,b.even]
  · intro t x y; rw [b.flip,w.flip t x y]
  · intro t x y; rw [b.sym,w.sym t x y]
  · intro t x y; rw [b.mirror,w.mirror t x y]
  intro u t x y
  rw [v.scale u t x y,b.scale,w.scale u t x y,Mode.degree,Nat.mul_add,Nat.mul_add,pow_add,pow_add]
  ring

theorem range_grade (F : ℕ → Tri) (m : ℕ) (b : ∀ i < m, Grade k (F i)) :
    Grade k (fun t x y => ∑ i ∈ range m, F i t x y) := by
  induction m with
  | zero =>
    simp only [range_zero,sum_empty]
    exact ⟨⟨fun _ _ _ _ _ _ => Poly.cn 0,fun _ _ _ => rfl,fun _ _ _ => rfl,
      fun _ _ _ => rfl,fun _ _ _ => rfl⟩,fun _ _ _ _ => (mul_zero _).symm⟩
  | succ m ih =>
    simp only [sum_range_succ]
    exact plus_grade (ih (fun _ l => b _ (by omega))) (b _ (by omega))

theorem series_grade (k : ℕ) (A : Coeff) : Grade k (series k A) := by
  apply range_grade (fun i t x y => ∑ j ∈ range ((k-i)/3+1),
    mono (modes k i j) (A i j) t x y)
  intro i l
  apply range_grade (fun j => mono (modes k i j) (A i j))
  intro j w
  have e := mode_grade (modes k i j) (A i j)
  rwa [show (modes k i j).degree = k by simp only [modes,Mode.degree]; omega] at e

theorem reading_coeff (n l : ℕ) (A : Coeff) :
    reading n l A = (scale:ℂ) * extract (2*n+order l)
      (fun d => test (dress (series (n+9) A)) 1 (point l) d) := by
  let k := n+9
  let c := (point l:ℂ)
  have u : (fun d => test (dress (series k A)) 1 c d) =
      ∑ i ∈ range (k+1), ∑ j ∈ range ((k-i)/3+1),
        fun d => A i j * test (source 0 (modes k i j)) 1 c d := by
    funext d
    have w (i : ℕ) := distribute (fun j => mono (modes k i j) (A i j)) ((k-i)/3+1) c d
    have r := distribute (fun i t x y => ∑ j ∈ range ((k-i)/3+1),
      mono (modes k i j) (A i j) t x y) (k+1) c d
    simp only [w,mode_test] at r
    simp only [Finset.sum_apply]
    exact r
  rw [u]
  simp only [map_sum,read_mul,reading,readMode,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [k,c]
  ring

theorem row_zero_relation {A : Coeff} (h : reading n 0 A = 0) :
    6*(entry (series (n+9) A) 0 1 - entry (series (n+9) A) 1 0) =
      (4*((n+9:ℕ):ℂ)^2+7*((n+9:ℕ):ℂ)+24)*A 0 0 := by
  have v := sample_read (series_grade (n+9) A) (by omega)
  rw [reading_coeff,show 2*n+order 0=2*(n+9)+6 by rw [show order 0=24 by rfl]; omega,
    show (point 0:ℂ)=2 by rw [show point 0=2 by rfl]; norm_num,v] at h
  have s := (mul_eq_zero.mp h).resolve_left (by norm_num [scale])
  have u : ((2:ℂ)*((n+9:ℕ):ℂ)+7) ≠ 0 := by
    exact_mod_cast (show 2*(n+9)+7 ≠ 0 by omega)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (192:ℂ) ≠ 0) u)
  unfold left right cubic at s
  rw [← constant_read A (n+9)]
  linear_combination -s

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mode_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.series_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.reading_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.row_zero_relation
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
