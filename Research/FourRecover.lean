import FourRecoverMixed

/-!
# Reconstruction from the last transposition

The equations are triangular after applying two consecutive
transpositions. The first and last transpositions commute. Only
two mixed systems in three letters have to be solved, at fixed
values of the fourth and second letters respectively.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}

def getMid (n : ℕ) : Module.End ℚ (Rows n) :=
  (solveMid n).comp (LinearMap.id - (leftTerm n).comp (front n) -
    (back n).comp (rightTerm n))

def getFront (n : ℕ) : Module.End ℚ (Rows n) :=
  (solveFront n).comp (getMid n -
    (middle n).comp ((midTerm n).comp (getMid n) + rightTerm n))

def rebuild (n : ℕ) : Module.End ℚ (Rows n) :=
  (leftTerm n).comp (getFront n) + (midTerm n).comp (getMid n) + rightTerm n

theorem getMid_back (h : Vanishes (Z n) q) : getMid n (back n q) = middle n q := by
  have z := congrArg (back n) ((fix_iff q).mp h)
  rw [map_add,map_add,back_left,front_back] at z
  have e : back n q - leftTerm n (front n (back n q)) -
      back n (rightTerm n (back n q)) = back n (midTerm n (middle n q)) := by
    exact sub_eq_of_eq_add (by rw [sub_eq_iff_eq_add]; nth_rw 1 [z]; abel)
  simp only [getMid,comp_apply,LinearMap.sub_apply,id_apply,e,solveMid_at]

theorem getFront_back (h : Vanishes (Z n) q) : getFront n (back n q) = front n q := by
  have z := congrArg (middle n) ((fix_iff q).mp h)
  rw [add_assoc,map_add] at z
  have e : middle n q - middle n (midTerm n (middle n q) + rightTerm n (back n q)) =
      middle n (leftTerm n (front n q)) := sub_eq_of_eq_add z
  simp only [getFront,comp_apply,LinearMap.sub_apply,LinearMap.add_apply,getMid_back h,e,solveFront_at]

theorem rebuild_back (h : Vanishes (Z n) q) : rebuild n (back n q) = q := by
  simp only [rebuild,LinearMap.add_apply,comp_apply,getMid_back h,getFront_back h]
  exact ((fix_iff q).mp h).symm

/-- Three consistency conditions for the recovered array. -/
def check (n : ℕ) : Rows n →ₗ[ℚ] (Rows n × Rows n × Rows n) :=
  (getFront n - (front n).comp (rebuild n)).prod
    ((getMid n - (middle n).comp (rebuild n)).prod
      (LinearMap.id - (back n).comp (rebuild n)))

theorem check_iff (r : Rows n) :
    check n r = 0 ↔ ∃ q : Rows n, Vanishes (Z n) q ∧ back n q = r := by
  constructor
  · intro h
    have f : getFront n r = front n (rebuild n r) :=
      sub_eq_zero.mp (congrArg Prod.fst h)
    have m : getMid n r = middle n (rebuild n r) :=
      sub_eq_zero.mp (congrArg (fun x => x.2.1) h)
    have b : r = back n (rebuild n r) := sub_eq_zero.mp (congrArg (fun x => x.2.2) h)
    refine ⟨rebuild n r,(fix_iff _).mpr ?_,b.symm⟩
    rw [← f,← m,← b]
    rfl
  · rintro ⟨q,h,rfl⟩
    change (getFront n (back n q) - front n (rebuild n (back n q)),
      getMid n (back n q) - middle n (rebuild n (back n q)),
      back n q - back n (rebuild n (back n q))) = (0,0,0)
    rw [getFront_back h,getMid_back h,rebuild_back h,sub_self,sub_self,sub_self]

#print axioms TasakaFour.Column.Recovery.rebuild_back
#print axioms TasakaFour.Column.Recovery.check_iff

end
end TasakaFour.Column.Recovery
