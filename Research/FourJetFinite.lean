import FourJetRealize
import FourJetLimit

/-! No bounded number of additional point evaluations forces the origin to vanish, even with the sixteen coefficient equations and selected joint estimates. -/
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

open Network

def three : List Spot := [(1/2,1,-(1/4)), (1,3/4,-(1/2)), (2/5,1,-(1/5))]

theorem network_tests (p : Grade k g) (h : Window k g) (v : ¬ Thin k g)
    (j : ∀ x y, g (x+y) x y = 0) (w : Off g three) (ne : g ≠ 0) : PartialTests k g := by
  obtain ⟨M,q⟩ := cube_max (show Scale (2*k) g from p.scale) p.poly ne
  have a := j 4 (-1)
  have b := j 3 (-2)
  have s := j 1 (-(1/4))
  norm_num at a b s
  have z : g 2 1 0 = 0 := by
    have u : g 2 1 0 = g (1+1) 1 1 := Network.equal p (by norm_num) (by norm_num) (by norm_num)
    rw [u,j]
  refine ⟨p,h,fun t x => by rw [j,sub_eq_add_neg,j],by rw [a,b,mul_zero,add_zero],v,
    ⟨M,q,?_,?_,local_model p v z q⟩⟩
  · norm_num [Off,three,atPt] at w
    have r := q.1
    norm_num [JointSmall,w.1,w.2.1,w.2.2,s]
    positivity
  intro t _ _
  have u : g 1 (1-2*t) (-t) = g ((1-t)+t) (1-t) t := by
    apply Network.equal p <;> ring
  rw [u,j,norm_zero]
  exact div_pos q.1 (by norm_num)

def Samples (ps : List Spot) (g : Tri) : Prop :=
  ∀ p ∈ ps, balance (lead (dress g)) p.1 p.2.1 p.2.2 = 0

theorem finite_obstruction (ps : List Spot) (d : 27+96*ps.length ≤ k) :
    ∃ g, PartialTests k g ∧ Samples ps g ∧ entry g 0 0 = 1 ∧
      entry g 0 1 ≠ entry g 1 0 ∧ ¬Residue g := by
  obtain ⟨n,r⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
  rw [add_comm] at r
  subst k
  obtain ⟨A,v,u,b,_⟩ := free12 n
  have s : (three ++ covers ps).length = 3+48*ps.length := by
    rw [List.length_append,count_pts]
    rfl
  obtain ⟨g,p,f,j,e,h,w⟩ := realize (m:=8) (k:=n+9) (three ++ covers ps)
    (entry (series (n+9) A)) (by rw [s]; omega) (by rw [s]; omega)
  have r : Off g three := by
    intro a l
    apply w a (List.mem_append_left _ l)
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl <;> norm_num
  obtain ⟨B,rfl⟩ := represent p
  have t := same_low e
  have z : B 0 0 = 1 := (t 0 0 (by decide) (by omega)).trans u
  have l : B 1 2 ≠ 0 := by rw [t 1 2 (by decide) (by omega)]; exact b
  have pass := pass_congr v t
  have a : entry (series (n+9) B) 0 0 = 1 := (constant_read _ _).trans z
  have ne : series (n+9) B ≠ 0 := by
    intro q
    rw [q,entry_zero] at a
    exact zero_ne_one a
  exact ⟨_,network_tests p ((window_iff _ _).mpr pass) (differs12 (by omega) l) j r ne,
    off_sample (off_append.mp h).2,a,pass_unequal pass z,f⟩

theorem necessary_samples (ps : List Spot)
    (h : ∀ g, PartialTests k g → Samples ps g → entry g 0 1 = entry g 1 0) :
    k < 27+96*ps.length := by
  by_contra! d
  obtain ⟨g,v,b,_,w,_⟩ := finite_obstruction ps d
  exact w (h g v b)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.network_tests
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.finite_obstruction
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.necessary_samples
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
