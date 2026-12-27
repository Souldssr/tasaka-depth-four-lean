import FourJetRecurrence

/-!
# Alternating the three changes of coordinates

The divided-power orbit of the even part involves six directions.
Only (1,1) remains after the five differences have been applied.
-/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}

def evenDiff (f : Slice) : Flow := fun n =>
  wave 1 1 f n + wave 1 (-1) f n - (wave 1 0 f n + wave 1 0 f n)

def anti (f : Slice) := f - flip f

def orbit (f : Slice) := f + turn f - flip (turn f)

def Pure (f : Slice) : Prop := ∀ n, orbit (anti (evenDiff f n)) = 0

theorem turn_add (f g : Slice) : turn (f+g) = turn f + turn g := by
  funext i j
  simp only [turn,ray_formula,Pi.add_apply,mul_add,sum_add_distrib]

theorem turn_sub (f g : Slice) : turn (f-g) = turn f - turn g := by
  funext i j
  exact ray_sub 1 1 f g j 0 i

theorem flip_add (f g : Slice) : flip (f+g) = flip f + flip g := rfl
theorem flip_sub (f g : Slice) : flip (f-g) = flip f - flip g := rfl

theorem Pure.rec (p : Pure f) (i j : ℕ) :
    4 * anti f (i+3) (j+7) - 17 * anti f (i+5) (j+5) + 4 * anti f (i+7) (j+3) = 0 := by
  let W : Flow := fun n => anti (wave 1 1 f n)
  let R : Flow := fun n => anti (wave 1 (-1) f n)
  let G : Flow := wave 1 0 f + wave 1 0 f
  let H : Flow := fun n => flip (G n)
  let B : Flow → Flow := fun u n => turn (u n)
  let T : Flow → Flow := fun u n => flip (u n)
  have w : Mode 1 1 W := (wave_mode 1 1 f).sub (wave_mode 1 1 f).flipped
  have r : Mode 1 (-1) R := (wave_mode 1 (-1) f).sub
    (by simpa using (wave_mode 1 (-1) f).flipped.reverse)
  have g : Mode 1 0 G := (wave_mode 1 0 f).add (wave_mode 1 0 f)
  have h : Mode 0 1 H := g.flipped
  have bw : Mode 0 1 (B W) := by simpa [B] using w.turned
  have br : Mode (-2) 1 (B R) := by
    have t : Mode ((-1:ℚ)-1) 1 (B R) := r.turned
    norm_num at t
    exact t
  have bg : Mode 1 (-1) (B G) := by simpa [B] using g.turned.reverse
  have bh : Mode 1 0 (B H) := by simpa [B] using h.turned
  have z : Mode 1 (-2) (0 : Flow) := by
    intro n
    funext a b
    simp [sq,dir]
  have e : screen W = 0 := by
    apply separate (v:=B H - G - T (B W)) (w:=H + B W - T (B H))
      (x:=R - B G + T (B G)) (y:=B R) (z:=0 - T (B R))
    · exact (bh.sub g).sub bw.flipped
    · exact (h.add bw).sub bh.flipped
    · exact (r.sub bg).add (by simpa [T] using bg.flipped.reverse)
    · exact br
    · exact z.sub br.flipped
    funext n
    have u := p n
    simp only [T,B,H,W,R,G,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,anti,orbit,evenDiff,
      turn_add,turn_sub,flip_add,flip_sub] at u ⊢
    apply Eq.trans _ u
    abel
  exact w.recurrence e 0 i j

#print axioms TasakaFour.Column.Jet.Pure.rec
end
end TasakaFour.Column.Jet
