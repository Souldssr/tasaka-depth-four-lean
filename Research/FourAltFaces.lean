import FourRecoverAlt

/-!
# The support forced by alternation

Vanishing of the alternating component already bounds the second
entry by the last one. If the bound is strict, the last slice splits
as the sum of two tensors, each symmetric in an adjacent pair.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
variable {A B C D : ℕ}

theorem alt_eq (h : alt n q = 0) (a b c d : ℕ) :
    values q a b c d - values q a b d c +
    (values q a d b c - values q a d c b) +
    (values q a c d b - values q a c b d) = 0 := by
  have e := congrArg (fun f => values f a b c d) h
  simp only [alt,comp_apply,cycle_at,back_at] at e
  exact e.trans (by simp [values])

theorem bound_second (hz : Vanishes (Z n) q) (h : alt n q = 0)
    (p : Peaks q A B C D) : B ≤ D := by
  by_contra! gt
  have hd := (p.caps hz).2
  have t : Tail B (values q) := fun a b c d ne => by have := p.val a b c d ne; omega
  have z (a b c : ℕ) : values q a b B c = 0 :=
    not_not.mp fun ne => gt.not_ge (le_trans (p.val _ _ _ _ ne).2.2.1 hd)
  have w (a b c : ℕ) : values q a b c B = 0 :=
    not_not.mp fun ne => gt.not_ge (p.val _ _ _ _ ne).2.2.2
  have sym (a b c : ℕ) : values q a B b c = values q a B c b := by
    have e := alt_eq h a B b c
    rw [z,w,w,z] at e
    linarith
  obtain ⟨u,hu,eu⟩ := p.second
  have e := second_face (equation_of_column hz) t u.c u.a u.d (by have := u.total; omega)
  rw [pair_sym (g := fun i j => values q u.a B i j) (fun i j _ => sym _ _ _),
    jump_vanish (g := fun i j => values q i j B u.d)
      (fun i j _ => (z _ _ _).trans (z _ _ _).symm),← eu,values_at,add_zero,neg_zero] at e
  exact hu e

def third (q : Rows n) (D : ℕ) : Triple.Form := fun x y t => values q x y D t
def remainder (q : Rows n) (D : ℕ) : Triple.Form := triL (values (back n q)) D

theorem split_last (q : Rows n) (D x y t : ℕ) :
    values q x y t D = third q D x y t + remainder q D x y t := by
  rw [third,remainder,triL,back_at]
  ring

theorem third_symm (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (lt : B < D) (x y t : ℕ) : third q D x y t = third q D y x t := by
  have hd := (p.caps hz).2
  by_cases ht : x+y+D+t=n
  · exact third_sym (equation_of_column hz)
      (fun a b c d ne => by have := p.val a b c d ne; omega) _ _ _ ht
  rw [third,third,off_weight _ _ _ _ _ ht,off_weight _ y x D t (by omega)]

theorem remainder_symm (h : alt n q = 0) (p : Peaks q A B C D)
    (lt : B < D) (x y t : ℕ) : remainder q D x y t = remainder q D x t y := by
  have e := alt_eq h x y t D
  have z (a b c : ℕ) : values q a D b c = 0 :=
    not_not.mp fun ne => lt.not_ge (p.val _ _ _ _ ne).2.1
  rw [z,z] at e
  simp only [remainder,triL,back_at]
  linarith

theorem alt_witness (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), Peaks q A B C D ∧ Vanishes (Z n) q ∧
      alt n q = 0 ∧ B ≤ D ∧ C ≤ D ∧ B ≤ A+1 := by
  obtain ⟨r,hr,e,u,_⟩ := alt_failure h
  obtain ⟨q,hq,rfl⟩ := (check_iff r).mp e
  obtain ⟨a,b,c,d,p⟩ := has_peaks (q:=q) (fun z => hr (by rw [z,map_zero]))
  exact ⟨q,a,b,c,d,p,hq,u,bound_second hq u p,(p.caps hq).2,(p.caps hq).1⟩

#print axioms TasakaFour.Column.Recovery.bound_second
#print axioms TasakaFour.Column.Recovery.third_symm
#print axioms TasakaFour.Column.Recovery.remainder_symm
#print axioms TasakaFour.Column.Recovery.alt_witness

end
end TasakaFour.Column.Recovery
