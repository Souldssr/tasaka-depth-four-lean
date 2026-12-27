import FourColumnBracket
import FourLayerGap

/-! # How the brackets recover the faces at a last maximum -/
namespace TasakaFour.Column
noncomputable section
variable {n m A B C D : ℕ} {q : Tensor}

def pass (q : Tensor) (m i j a : ℕ) :=
  -jump a i (fun u v => bracket q m u v j) -
    jump a j (fun u v => bracket q m i u v)

theorem third_from_brackets (he : Equation n q) (hb : Box n m q)
    (hf : ∀ i j a, q m i j a = 0) (i j a : ℕ) :
    q i j m a = q i m j a + q j m i a + pass q m j i a := by
  have e : frontComm q m j i a = pass q m j i a := bracket_top he hb j i a
  rw [frontComm,hf] at e
  linear_combination e

theorem last_from_brackets (he : Equation n q) (hb : Box n m q)
    (hf : ∀ i j a, q m i j a = 0) (i j a : ℕ) :
    q i j a m = q i m j a + q j m i a + q a m i j +
      pass q m j i a + pass q m a i j + pass q m a j i - bracket q m a j i := by
  have h : frontComm q m a j i = pass q m a j i := bracket_top he hb a j i
  rw [bracket,h,backComm,third_from_brackets he hb hf i j a,third_from_brackets he hb hf i a j]
  ring

theorem bracket_face (he : Equation n q) (hb : Box n m q)
    (hf : ∀ i j a, q m i j a = 0) (h : ∀ i j a, bracket q m i j a = 0) :
    (∀ a b d, a+b+m+d=n → two (fun i j => q b m i j) a d = 0) ∧
    (∀ i j a, q i j a m = q i m j a + q j m i a + q a m i j) := by
  have z (i j a : ℕ) : pass q m i j a = 0 := by
    simp [pass,jump,h]
  constructor
  · intro a b d ht
    rw [two_eq,second_face he (fun _ _ _ _ ne => (hb _ _ _ _ ne).2.2) _ _ _ ht]
    refine neg_eq_zero.mpr (jump_vanish ?_)
    intro i j _
    rw [third_from_brackets he hb hf i j d,third_from_brackets he hb hf j i d,z,z]
    ring
  · intro i j a
    rw [last_from_brackets he hb hf i j a,h,z,z,z]
    ring

namespace LastLayer
variable {w : Rows n} (p : LastLayer w A B C D)

include p in
theorem box : Box n D (values w) := by
  apply boxed
  intro v hv
  have := p.top v hv
  have := p.a_lt
  have := p.b_le
  have := p.c_le
  omega

include p in
theorem first_zero (i j a : ℕ) : values w D i j a = 0 := by
  unfold values
  split
  next h =>
    by_contra ne
    exact p.a_lt.not_ge (p.top ⟨D,i,j,a,h⟩ ne).1
  next => rfl

include p in
theorem bracket_ne (hn : 35 ≤ n) :
    ∃ i j a, bracket (values w) D i j a ≠ 0 := by
  by_contra! h
  obtain ⟨eq,last⟩ :=
    bracket_face (equation_of_column p.vanish) p.box p.first_zero h
  obtain ⟨_,_,ep,_⟩ := parameters hn
  have := p.below
  obtain ⟨_,ht,_⟩ := tests_zero (h := first_ok n) (hr := last_ok n) p.tested
  have z := kill_second (m := D) ht (by omega) eq
  obtain ⟨v,hv,e⟩ := p.last
  have r := last v.a v.b v.c
  rw [z,z,z,← e,values_at] at r
  exact hv (by simpa using r)

end LastLayer
#print axioms TasakaFour.Column.third_from_brackets
#print axioms TasakaFour.Column.last_from_brackets
#print axioms TasakaFour.Column.LastLayer.bracket_ne
end
end TasakaFour.Column
