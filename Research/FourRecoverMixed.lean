import FourRecoverTerms

/-!
# The two mixed systems

On a fixed fourth letter the middle difference of the left correction
recovers the front difference. On a fixed second letter the last
difference of the middle correction recovers the middle difference.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}

theorem front_detect (h : middle n (leftTerm n q) = 0) : front n q = 0 := by
  funext u
  rw [← values_at (front n q) u,front_at,Pi.zero_apply,sub_eq_zero]
  let F : Mixed.Data := fun a b c => values q a b c u.d
  refine Mixed.detect_column (n:=u.a+u.b+u.c) F ?_ u.a u.b u.c rfl
  intro a b c e
  have := u.total
  have t := congrFun h ⟨a,b,c,u.d,by omega⟩
  change -Mixed.tilt F a b c / 2 - -Mixed.tilt F a c b / 2 = 0 at t
  linarith

theorem middle_detect (h : back n (midTerm n q) = 0) : middle n q = 0 := by
  funext u
  rw [← values_at (middle n q) u,middle_at,Pi.zero_apply,sub_eq_zero]
  refine Mixed.detect_column (n:=u.b+u.c+u.d) (values q u.a) ?_ u.b u.c u.d rfl
  intro a b c e
  have := u.total
  have t := congrFun h ⟨a,u.a,b,c,by omega⟩
  change -Mixed.tilt (values q u.a) a b c / 2 - -Mixed.tilt (values q u.a) a c b / 2 = 0 at t
  linarith

def undo (P T : Module.End ℚ (Rows n)) : Module.End ℚ (Rows n) :=
  (range P).subtype.comp (T.domRestrict (range P)).leftInverse

theorem undo_at (P T : Module.End ℚ (Rows n)) (h : ∀ q, T q = 0 → P q = 0)
    (d : ∀ q, P (P q) = P q + P q) (q : Rows n) :
    undo P T (T (P q)) = P q := by
  have inj : Function.Injective (T.domRestrict (range P)) := by
    apply ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    rintro ⟨r,hr⟩ ht
    apply Subtype.ext
    have z := h r (mem_ker.mp ht)
    change r = 0
    obtain ⟨s,rfl⟩ := hr
    rw [d] at z
    funext u
    have e := congrFun z u
    rw [Pi.add_apply,Pi.zero_apply] at e
    exact show P s u = 0 by linarith
  exact congrArg (range P).subtype (leftInverse_apply_of_inj (ker_eq_bot.mpr inj) (P.rangeRestrict q))

def solveMid (n : ℕ) := undo (middle n) ((back n).comp (midTerm n))
def solveFront (n : ℕ) := undo (front n) ((middle n).comp (leftTerm n))

theorem solveMid_at (q : Rows n) :
    solveMid n (back n (midTerm n (middle n q))) = middle n q :=
  undo_at (middle n) ((back n).comp (midTerm n)) (fun _ h => middle_detect h) middle_twice q

theorem solveFront_at (q : Rows n) :
    solveFront n (middle n (leftTerm n (front n q))) = front n q :=
  undo_at (front n) ((middle n).comp (leftTerm n)) (fun _ h => front_detect h) front_twice q

#print axioms TasakaFour.Column.Recovery.solveMid_at
#print axioms TasakaFour.Column.Recovery.solveFront_at

end
end TasakaFour.Column.Recovery
