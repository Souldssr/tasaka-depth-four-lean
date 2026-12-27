import FourCrownThreshold

/-! The three-ray estimate and the paired condition alone allow nonzero
examples. The next sample detects one even after imposing every symmetry. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Example

def cut (q v : ℂ) : Tri := fun t x y =>
  q^4 * (t*x*y*(x-y))^2 - v*(energy t x y)^4

def trial : Tri := fun t x y =>
  cut 46 1600 t x y * cut 30 576 t x y * cut 39 900 t x y

theorem prod {k j : ℕ} (p : Grade k f) (r : Grade j g) :
    Grade (k+j) (fun t x y => f t x y * g t x y) := by
  refine ⟨⟨fun _ _ _ a b c => (p.poly _ _ _ a b c).mul (r.poly _ _ _ a b c),
    ?_,?_,?_,?_⟩,?_⟩
  · intro t x y; rw [p.even,r.even]
  · intro t x y; rw [p.flip,r.flip]
  · intro t x y; rw [p.sym,r.sym]
  · intro t x y; rw [p.mirror,r.mirror]
  intro u t x y
  rw [p.scale,r.scale,mul_add,pow_add]
  ring

theorem cut_grade (q v : ℂ) : Grade 4 (cut q v) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro _ _ _ a b c
    exact ((Poly.cn (q^4)).mul ((((a.mul b).mul c).mul (b.sub c)).pow 2)).sub
      ((Poly.cn v).mul (((((a.pow 2).add (b.pow 2)).add (c.pow 2)).add
        ((b.sub c).pow 2)).pow 4))
  · intro t x y; unfold cut; rw [show energy (-t) x y = energy t x y by unfold energy; ring]
    ring
  · intro t x y; unfold cut
    rw [show energy t (-x) (-y) = energy t x y by unfold energy; ring]
    ring
  · intro t x y; unfold cut; rw [show energy t y x = energy t x y by unfold energy; ring]
    ring
  · intro t x y; unfold cut
    rw [show energy t x (x-y) = energy t x y by unfold energy; ring]
    ring
  intro u t x y
  unfold cut
  rw [show energy (u*t) (u*x) (u*y) = u^2*energy t x y by unfold energy; ring]
  ring

theorem degree : Grade 12 trial :=
  prod (prod (cut_grade _ _) (cut_grade _ _)) (cut_grade _ _)

theorem ridge (b c : ℂ) : trial (b+c) b c = trial (b-c) b (-c) := by
  have a : energy (b+c) b c = energy (b-c) b (-c) := by unfold energy; ring
  have d : ((b+c)*b*c*(b-c))^2 = ((b-c)*b*(-c)*(b- -c))^2 := by ring
  simp only [trial,cut,a,d]

theorem paired (b c : ℂ) : lead (dress trial) b c 0 b c = 0 := by
  have p := (frame_dress degree.poly).mpr degree.toInvariant
  have a := p.pair_eq b c
  have d := shell_frame.pair_eq b c
  rw [shell_paired] at d
  simp only [EdgeOrder.ridge,dress,sub_neg_eq_add,← sub_eq_add_neg b c] at a d
  rw [ridge] at a
  linear_combination a/4 - trial (b-c) b (-c) * d/4

theorem rays (u : ℂ) :
    trial (2*u) (4*u) (-u) = 0 ∧ trial (2*u) (3*u) (-u) = 0 ∧
    trial u (3*u) (-2*u) = 0 := by
  have a (t x y : ℂ) : trial (u*t) (u*x) (u*y) = u^(2*12)*trial t x y :=
    degree.scale u t x y
  have l := a 2 4 (-1)
  have m := a 2 3 (-1)
  have r := a 1 3 (-2)
  simp only [mul_comm u,one_mul,neg_one_mul] at l m r
  rw [l,m,r]
  norm_num [trial,cut,energy]

theorem nonzero : trial 1 0 0 ≠ 0 := by
  norm_num [trial,cut,energy]

set_option maxHeartbeats 5000000 in
theorem misses : balance (lead (dress trial)) 1 2 4 =
    55899474005610608832773764554424320000 := by
  norm_num [balance,lead,around,dress,shell,disc,fence,trial,cut,energy]

theorem excluded : ¬Residue trial := by
  intro h
  have z := h.sum 1 2 4
  rw [misses] at z
  norm_num at z

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.degree
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.ridge
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.rays
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.paired
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.nonzero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.misses
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.excluded
end Example
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
