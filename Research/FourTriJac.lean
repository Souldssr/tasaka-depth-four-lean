import FourStrictRank

/-!
# The last two slices of the triangular Jacobi equation

The third slot at the bound vanishes. At the preceding level the
two-variable skew form is an extended even period polynomial.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}

structure TriJac (s : ℕ) (F : Triple.Form) : Prop where
  wt : ∀ i j k, F i j k ≠ 0 → i+j+k=s
  skew : ∀ i j k, F i j k = -F j i k
  jac : ∀ i j k, F i j k + F j k i + F k i j = 0
  eqn : triangular s F

def level (F : Triple.Form) (k : ℕ) : Slice := fun i j => F i j k

theorem tri_last {A B C D : ℕ} (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (h : B < D) :
    TriJac (n-D) (commFace q D) := by
  refine ⟨?_,?_,?_,last_triangular hz p h⟩
  · intro i j k ne
    by_contra t
    apply ne
    rw [commFace,frontComm,off_weight _ _ _ _ _ (by omega),
      off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega),
      off_weight _ _ _ _ _ (by omega)]
    ring
  · intro i j k
    unfold commFace frontComm
    ring
  intro i j k
  unfold commFace frontComm
  ring

namespace TriJac
variable (p : TriJac s F)
include p

theorem move (a x y : ℕ) :
    lowerSum (level F y) a x = lowerSum (level F x) a y := by
  by_cases t : a+x+y=s
  · have e := p.eqn a x y t
    simp only [mul_sub,sum_sub_distrib] at e
    exact sub_eq_zero.mp e
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have u : F i (a+x-i) y = 0 := not_not.mp fun ne => t (by have := p.wt _ _ _ ne; omega)
  have v : F i (a+y-i) x = 0 := not_not.mp fun ne => t (by have := p.wt _ _ _ ne; omega)
  rw [level,level,u,v]

theorem top_zero (c : capped m F) (i j : ℕ) : F i j m = 0 := by
  have h (a b : ℕ) : lowerSum (level F m) a b = 0 := by
    rw [p.move]
    apply sum_eq_zero
    intro u hu
    have := mem_range.mp hu
    rw [level,c _ _ _ (by omega),mul_zero]
  have e := jump_detect (halves (level F m)) (i+j) (fun a b _ => by
    rw [halves_jump (f:=level F m) (fun a b => p.skew a b m),h,neg_zero]) i j rfl
  exact (halves_eq (f:=level F m) (fun a b => p.skew a b m) i j).symm.trans (sub_eq_zero.mpr e)

theorem top_sym (c : capped m F) (i j : ℕ) : F i m j = F j m i := by
  have t := p.jac i m j
  rw [p.top_zero c,p.skew m j] at t
  linarith

theorem below (c : capped (m+1) F) (i j : ℕ) :
    lowerSum (level F m) (i+1) j = bin (i+1) i * F i (m+1) j := by
  rw [p.move,lowerSum,sum_range_succ]
  have z : (∑ u ∈ range i, bin (i+1) u * level F j u (i+1+m-u)) = 0 := by
    apply sum_eq_zero
    intro u hu
    have := mem_range.mp hu
    rw [level,c _ _ _ (by omega),mul_zero]
  rw [z,zero_add,show i+1+m-i=m+1 by omega]
  rfl

theorem scale (c : capped (m+1) F) (i j : ℕ) :
    bin (i+1) i * lowerSum (level F m) (j+1) i =
    bin (j+1) j * lowerSum (level F m) (i+1) j := by
  rw [p.below c,p.below c,p.top_sym c j i]
  ring

theorem period (c : capped (m+1) F) (r : ℕ) (x y : ℚ) :
    let H := Period.form r (halves (level F m))
    H x y = H (x-y) y + H x (x-y) :=
  Period.period (shift_sym (f:=level F m) (p.scale c) (fun i j => p.skew i j m) r) x y

theorem active (c : capped (m+1) F) (a : ∃ i j, F i (m+1) j ≠ 0) :
    ∃ i j, level F m i j ≠ 0 := by
  obtain ⟨i,j,h⟩ := a
  by_contra! z
  have t := p.below c i j
  simp only [lowerSum,z,mul_zero,sum_const_zero] at t
  exact mul_ne_zero (by have := bin_next_gt i; linarith) h t.symm

end TriJac

#print axioms TasakaFour.Column.Recovery.tri_last
#print axioms TasakaFour.Column.Recovery.TriJac.period
#print axioms TasakaFour.Column.Recovery.TriJac.active

end
end TasakaFour.Column.Recovery
