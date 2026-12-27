import FourCrownBalance

/-! Division leaves a polynomial invariant under triangle reflections.
The cancellation is polynomial, hence also holds at zeroes of the divisor. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

def dress (g : Tri) : Tri := fun t x y => shell t x y * g t x y

structure Invariant (g : Tri) : Prop where
  poly : Poly3 g
  even : ∀ t x y, g (-t) x y = g t x y
  flip : ∀ t x y, g t (-x) (-y) = g t x y
  sym : ∀ t x y, g t y x = g t x y
  mirror : ∀ t x y, g t x (x-y) = g t x y

theorem cancel_shell (p : Poly3 g) (h : ∀ t x y, shell t x y * g t x y = 0)
    (t x y : ℂ) : g t x y = 0 := by
  refine Poly.cancel (shell_poly _ _ _ (.var 0) (.var 1) (.var 2))
    (p _ _ _ (.var 0) (.var 1) (.var 2)) ![1,3,5,0] ?_ (fun i => h _ _ _) ![t,x,y,0]
  change shell 1 3 5 ≠ 0
  norm_num [shell,disc,fence]

theorem frame_dress (p : Poly3 g) : Frame (dress g) ↔ Invariant g := by
  have u := shell_frame
  constructor
  · intro h
    refine ⟨p,?_,?_,?_,?_⟩
    · intro t x y
      apply sub_eq_zero.mp
      apply cancel_shell (g:=fun a b c => g (-a) b c - g a b c)
        (fun _ _ _ a b c => (p _ _ _ a.neg b c).sub (p _ _ _ a b c))
      intro a b c
      have z := h.odd a b c
      rw [dress,dress,u.odd] at z
      linear_combination -z
    · intro t x y
      apply sub_eq_zero.mp
      apply cancel_shell (g:=fun a b c => g a (-b) (-c) - g a b c)
        (fun _ _ _ a b c => (p _ _ _ a b.neg c.neg).sub (p _ _ _ a b c))
      intro a b c
      have z := h.flip a b c
      rw [dress,dress,u.flip] at z
      linear_combination z
    · intro t x y
      apply sub_eq_zero.mp
      apply cancel_shell (g:=fun a b c => g a c b - g a b c)
        (fun _ _ _ a b c => (p _ _ _ a c b).sub (p _ _ _ a b c))
      intro a b c
      have z := h.anti a b c
      rw [dress,dress,u.anti] at z
      linear_combination -z
    intro t x y
    apply sub_eq_zero.mp
    apply cancel_shell (g:=fun a b c => g a b (b-c) - g a b c)
      (fun _ _ _ a b c => (p _ _ _ a b (b.sub c)).sub (p _ _ _ a b c))
    intro a b c
    have z := h.mirror a b c
    rw [dress,dress,u.mirror] at z
    linear_combination -z
  intro h
  refine ⟨fun _ _ _ a b c => (u.poly _ _ _ a b c).mul (p _ _ _ a b c),
    ?_,?_,?_,?_,?_⟩
  · intro t x y; rw [dress,dress,u.odd,h.even,neg_mul]
  · intro t x y; rw [dress,dress,u.flip,h.flip]
  · intro t x y; rw [dress,dress,u.anti,h.sym,neg_mul]
  · intro t x y; rw [dress,dress,u.mirror,h.mirror,neg_mul]
  intro x y; rw [dress,u.edge,zero_mul]

structure Residue (g : Tri) : Prop extends Invariant g where
  sum : ∀ b c d, balance (lead (dress g)) b c d = 0

theorem leader_quotient (f : Tri) :
    Leader f ↔ ∃ g, Residue g ∧ f = dress g := by
  rw [leader_iff]
  constructor
  · rintro ⟨p,z⟩
    obtain ⟨g,pg,e⟩ := p.factor.quot
    have s : f = dress g := funext fun a => funext fun b => funext fun c => e a b c
    rw [s] at p z
    exact ⟨g,⟨(frame_dress pg).mp p,z⟩,s⟩
  rintro ⟨g,h,rfl⟩
  exact ⟨(frame_dress h.poly).mpr h.toInvariant,h.sum⟩

theorem Residue.ridge (h : Residue g) (b c : ℂ) :
    g (b+c) b c = g (b-c) b (-c) :=
  ((leader_quotient _).mpr ⟨g,h,rfl⟩).ridge_even h.poly (fun _ _ _ => rfl) b c

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.frame_dress
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.leader_quotient
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.ridge

end
end TasakaFour.EvenRows.Graph.EdgeOrder
