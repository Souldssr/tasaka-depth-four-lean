import FourMixedSkew
import FourShift

/-!
# Detecting a skew polynomial by the symmetry of an average

Starting with the skew pair x,y, average over y+x and y-x, then
interchange y and z. A zero difference forces the polynomial to
vanish. The proof uses both translations of z to move the symmetry
to the mixed-parity lemma.
-/
namespace TasakaFour.Mixed
noncomputable section
open BrownThree Polynomial

def swap (f : Tri) : Tri := fun x y z => f x z y
def along (f : Tri) : Tri := fun x y z => (f x (y+x) z + f x (y-x) z)/2

variable {f g : Tri}

theorem Skew.of_both (p : Poly3 g) (h : Skew (both g)) : Skew g := by
  refine ⟨p,?_,?_,?_,?_⟩
  · have s : g = fun x y z => -g y x z := by
      apply both_inj p (fun _ _ _ a b c => (p _ _ _ b a c).neg)
      intro x y z
      rw [h.swap]
      unfold both shiftX shiftY
      dsimp only
      rw [show z+y+x=z+x+y by ring,show z+y-x=z-x+y by ring,show z-y+x=z+x-y by ring,
        show z-y-x=z-x-y by ring]
      ring
    exact fun x y z => congrFun (congrFun (congrFun s x) y) z
  · have s : (fun x y z => g (-x) y z) = g := by
      apply both_inj (f := fun x y z => g (-x) y z) (fun x y z a b c => p (fun t => -x t) y z a.neg b c) p
      intro x y z
      rw [← h.evenX]
      unfold both shiftX shiftY
      dsimp only
      rw [← sub_eq_add_neg,sub_neg_eq_add]
      ring
    exact fun x y z => congrFun (congrFun (congrFun s x) y) z
  · have s : (fun x y z => g x y (-z)) = g := by
      apply both_inj (f := fun x y z => g x y (-z)) (fun x y z a b c => p x y (fun t => -z t) a b c.neg) p
      intro x y z
      rw [← h.evenZ]
      unfold both shiftX shiftY
      dsimp only
      rw [show -z+x+y=-(z-x-y) by ring,show -z+x-y=-(z-x+y) by ring,
        show -z-x+y=-(z+x-y) by ring,show -z-x-y=-(z+x+y) by ring]
      ring
    exact fun x y z => congrFun (congrFun (congrFun s x) y) z
  · intro x z
    have line : Poly1 (fun t => g x 0 t) :=
      (p _ _ _ (.cn x) (.cn 0) (.var 0)).line
        (u := fun t _ => t) (fun _ => ⟨X,fun t => by simp⟩)
    apply cancel_line line x _ z
    intro t
    have r := h.boundary x t
    simp only [both,shiftX,shiftY,add_zero,sub_zero] at r
    linear_combination 2 * r

theorem swap_poly (p : Poly3 f) : Poly3 (swap f) := fun _ _ _ a b c => p _ _ _ a c b

theorem along_poly (p : Poly3 f) : Poly3 (along f) := by
  intro x y z a b c
  simp only [along,div_eq_mul_inv]
  exact ((p _ _ _ a (b.add a) c).add (p _ _ _ a (b.sub a) c)).mul (.cn _)

theorem along_inj (p : Poly3 f) (q : Poly3 g) (e : along f = along g) : f = g := by
  have s : swap f = swap g :=
    shiftX_inj (swap_poly p) (swap_poly q)
      (fun x y z => congrFun (congrFun (congrFun e x) z) y)
  exact funext fun x => funext fun y => funext fun z => congrFun (congrFun (congrFun s x) z) y

theorem commute (f : Tri) (x y z : ℂ) :
    shiftX (along f) x y z = along (shiftX f) x y z := by
  unfold along shiftX
  ring

theorem along_symmetric (p : Poly3 f)
    (e : ∀ x y z, along (shiftX f) x y z = along (shiftX f) x z y) :
    f = swap f := by
  apply along_inj p (swap_poly p)
  apply shiftX_inj (along_poly p) (along_poly (swap_poly p))
  intro x y z
  rw [commute,e]
  rfl

theorem detect (p : Skew f) (l : HasLift f)
    (e : ∀ x y z, along f x y z = along f x z y) (x y z : ℂ) : f x y z = 0 := by
  obtain ⟨g,q,s⟩ := l
  have v : both g = f := funext fun a => funext fun b => funext fun c => s a b c
  subst f
  have r := along_symmetric (shiftY_poly q) e
  have h : SymShift g := by
    intro a b c
    have t := congrFun (congrFun (congrFun r a) b) c
    unfold swap shiftY at t
    linear_combination 2*t
  simp [both,shiftX,shiftY,(Skew.of_both q p).zero h]

#print axioms TasakaFour.Mixed.detect
end
end TasakaFour.Mixed
