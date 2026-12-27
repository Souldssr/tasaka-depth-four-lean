import FourCrownOscillation

/-! The unprojected two-triangle area is the simultaneous period
operator on a double commutator. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

def alternating (v : Rows n) := v - lastFlip n v - A n (v - lastFlip n v)

theorem double_split (v : Rows n) :
    doubleRow v = alternating v - halfTurn n (alternating v) := by
  have h : lastFlip n (alternating v) = -alternating v := by
    funext i
    simp only [alternating,lastFlip_apply,A_apply,Pi.sub_apply,Pi.neg_apply,flip,half,
      Equiv.coe_fn_mk]
    ring!
  have e : rot n (alternating v) = -moveThird n (alternating v) := by
    change moveThird n (lastFlip n (alternating v)) = _
    rw [h,map_neg]
  rw [doubleRow,dynkin_eq]
  change nest n (alternating v) = _
  rw [nest_eq,e,h,map_neg]
  abel

def both (v : Rows n) (x y z w : ℂ) := R (defect (form v) x y) z w

theorem both_sub (u v : Rows n) (x y z w : ℂ) :
    both (u-v) x y z w = both u x y z w - both v x y z w := by
  simp only [both,R,defect,form,Pi.sub_apply,Rat.cast_sub,sub_mul,sum_sub_distrib]
  ring

theorem both_half (v : Rows n) (x y z w : ℂ) :
    both (halfTurn n v) x y z w = both v z w x y := by
  change both (v ∘ half n) _ _ _ _ = _
  simp only [both,R,defect,form_half]
  ring

def singleTerm (x y z w : ℂ) (u : Quad n) : ℂ :=
  two u.a u.b x y * two u.c u.d z w

theorem both_sum (v : Rows n) (x y z w : ℂ) :
    both v x y z w = ∑ i, (v i : ℂ) * singleTerm x y z w i := by
  simp only [both,R,defect,form,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold singleTerm two
  ring

theorem perm_sum (v : Rows n) (q : Quad n → ℂ) (e : Quad n ≃ Quad n) :
    (∑ u, (v (e u) : ℂ) * q u) = ∑ u, (v u : ℂ) * q (e.symm u) := by
  simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun u => (v u : ℂ) * q (e.symm u))

theorem both_alternating (v : Rows n) (x y z w : ℂ) :
    both (alternating v) x y z w =
      ∑ i, (v i : ℂ) * (triangle distance i.a i.b 0 x y * triangle distance i.c i.d 0 z w) := by
  let q : Quad n → ℂ := singleTerm x y z w
  let l := ((half n).trans (flip n)).trans (half n)
  rw [both_sum]
  change (∑ u, ((v u-v (l u) - (v (flip n u)-v (((flip n).trans l) u)) : ℚ) : ℂ) * q u) = _
  simp only [Rat.cast_sub,sub_mul,sum_sub_distrib]
  rw [perm_sum v q l,perm_sum v q (flip n),perm_sum v q ((flip n).trans l)]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e (a b : ℕ) (s t : ℂ) : bi distance a b 0 s t = two a b s t := by
    rw [bi,distance_base,distance_base,distance_base]; rfl
  simp only [triangle,e,q,l,singleTerm,Equiv.symm_trans,Equiv.trans_apply,
    flip,half,Equiv.coe_fn_symm_mk]
  ring

theorem both_double (v : Rows n) (x y z w : ℂ) :
    both (doubleRow v) x y z w = area distance v 0 x y 0 z w := by
  rw [double_split,both_sub,both_half,both_alternating,both_alternating,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

#print axioms TasakaFour.EvenRows.Graph.double_split
#print axioms TasakaFour.EvenRows.Graph.both_double
end
end TasakaFour.EvenRows.Graph
