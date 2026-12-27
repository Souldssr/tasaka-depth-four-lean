import FourJet

/-!
# Separating a direction using five commuting differences

The variable n counts pairs of derivatives.  At step n each summand
is a power of a second directional derivative.  Subtracting one more
second derivative kills the summand in that direction at every step.
-/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}

abbrev Flow := ℕ → Slice

def sq (a b : ℚ) (f : Slice) := dir a b (dir a b f)

def wave (a b : ℚ) (f : Slice) : Flow := fun n => ray a b f (2*n)

def Mode (a b : ℚ) (u : Flow) : Prop := ∀ n, u (n+1) = sq a b (u n)

def kill (a b : ℚ) (u : Flow) : Flow := fun n => u (n+1) - sq a b (u n)

theorem sq_sub (a b : ℚ) (f g : Slice) : sq a b (f - g) = sq a b f - sq a b g := by
  funext i j
  simp only [sq,dir,Pi.sub_apply]
  ring

theorem sq_comm (a b c d : ℚ) (f : Slice) : sq a b (sq c d f) = sq c d (sq a b f) := by
  unfold sq
  rw [dir_comm a b c d,dir_comm a b c d,dir_comm a b c d,dir_comm a b c d]

variable {u v : Flow}

theorem wave_mode (a b : ℚ) (f : Slice) : Mode a b (wave a b f) := by
  intro n
  simp only [wave,show 2*(n+1)=2*n+1+1 by omega,ray,sq]

theorem Mode.reverse (h : Mode a b u) : Mode (-a) (-b) u := by
  intro n
  rw [h]
  funext i j
  simp only [sq,dir]
  ring

theorem Mode.sub (h : Mode a b u) (k : Mode a b v) : Mode a b (u - v) := by
  intro n
  simp only [Pi.sub_apply,h n,k n,sq_sub]

theorem Mode.add (h : Mode a b u) (k : Mode a b v) : Mode a b (u + v) := by
  intro n
  funext i j
  simp only [Pi.add_apply,h n,k n,sq,dir]
  ring

theorem Mode.flipped (h : Mode a b u) : Mode b a (fun n => flip (u n)) := by
  intro n
  dsimp only
  rw [h,sq,sq,dir_flip,dir_flip]

theorem Mode.turned (h : Mode a b u) : Mode (b-a) a (fun n => turn (u n)) := by
  intro n
  dsimp only
  rw [h,sq,sq,turn_dir,turn_dir]

theorem Mode.after (h : Mode a b u) (c d : ℚ) : Mode a b (kill c d u) := by
  intro n
  rw [kill,kill,h (n+1),sq_sub,sq_comm a b c d,h n]

theorem kill_add (u v : Flow) (a b : ℚ) : kill a b (u+v) = kill a b u + kill a b v := by
  funext n i j
  simp only [kill,Pi.add_apply,Pi.sub_apply,sq,dir]
  ring

theorem Mode.out (h : Mode a b u) : kill a b u = 0 := by
  funext n
  exact sub_eq_zero.mpr (h n)

theorem kill_zero (a b : ℚ) : kill a b 0 = 0 := by
  funext n i j
  simp [kill,sq,dir]

theorem kill_rest {v : Flow} (h : Mode a b u) (e : u + v = 0) : kill a b v = 0 := by
  have t := congrArg (kill a b) e
  rwa [kill_add,h.out,zero_add,kill_zero] at t

def screen (u : Flow) := kill 1 (-2) (kill (-2) 1 (kill 1 (-1) (kill 0 1 (kill 1 0 u))))

theorem separate {v w x y z : Flow}
    (h : Mode 1 0 v) (k : Mode 0 1 w) (l : Mode 1 (-1) x)
    (t : Mode (-2) 1 y) (j : Mode 1 (-2) z)
    (e : v + (w + (x + (y + (z + u)))) = 0) : screen u = 0 := by
  have e₁ := kill_rest h e
  simp only [kill_add] at e₁
  have e₂ := kill_rest (k.after 1 0) e₁
  simp only [kill_add] at e₂
  have e₃ := kill_rest ((l.after 1 0).after 0 1) e₂
  simp only [kill_add] at e₃
  have e₄ := kill_rest (((t.after 1 0).after 0 1).after 1 (-1)) e₃
  rw [kill_add] at e₄
  exact kill_rest ((((j.after 1 0).after 0 1).after 1 (-1)).after (-2) 1) e₄

#print axioms TasakaFour.Column.Jet.separate
end
end TasakaFour.Column.Jet
