import FourOuter

/-! # On a top diagonal the large rows of the two-letter equations vanish -/
namespace TasakaFour.Column
noncomputable section
variable {S : ℕ}

namespace Triple
variable {F : Form}

theorem Compatible.far (p : Compatible S F) {a b c : ℕ} (hs : b+c=S)
    (ha : min b c + 1 < a) :
    jump a b (fun i j => cut F i j c) = 0 := by
  cases a with
  | zero => omega
  | succ x =>
    rw [p.boundary x b c hs]
    have z : comm F x (b+1) c = 0 := by
      by_contra ne
      have := p.limits x (b+1) c ne
      have hne : x ≠ b+1 := by
        rintro rfl
        exact ne (by unfold comm; rw [sub_self])
      omega
    rw [z,mul_zero]

theorem Compatible.outside (p : Compatible S F) {a b c : ℕ} (hs : b+c=S)
    (ha : min b c + 1 < a) : comm F b c a = 0 := by
  by_contra ne
  have := p.limits b c a ne
  omega
end Triple

variable {n m b c a : ℕ} {q : Tensor}

theorem two_farL (he : Equation n q) (hb : Box n m q) (h : Above q (b+c))
    (ha : min b c + 1 < a) (d : ℕ) : two (diffL q b c) a d = 0 := by
  have p := compatibleL he hb h d
  have e := outerL he hb a b c d
  rw [p.far rfl ha,p.far (show c+b=b+c by omega) (by omega),add_zero,sub_zero] at e
  exact e

theorem two_farR (he : Equation n q) (hb : Box n m q) (h : Above q (b+c))
    (ha : min b c + 1 < a) (d : ℕ) : two (diffR q b c) a d = 0 := by
  have p := compatibleR he hb h d
  have e := outerR he hb a b c d
  rw [p.outside rfl ha,p.far rfl ha,p.far (show c+b=b+c by omega) (by omega),
    add_zero,add_zero,sub_zero] at e
  exact e

def between (q : Tensor) (b c : ℕ) : Slice := fun i j => q i b c j - q i c b j

theorem far_left (he : Equation n q) (hb : Box n m q) (h : Above q (b+c))
    (ha : min b c + 1 < a) (d : ℕ) :
    diffL q b c a d = between q b c a d := by
  have e := (compatibleL he hb h d).outside rfl ha
  unfold Triple.comm Triple.cut triL at e
  unfold diffL between
  linear_combination e

theorem far_right (he : Equation n q) (hb : Box n m q) (h : Above q (b+c))
    (ha : min b c + 1 < a) (d : ℕ) :
    between q b c d a = diffR q b c d a := by
  have e := (compatibleR he hb h d).outside rfl ha
  unfold Triple.comm Triple.cut triR at e
  unfold diffR between
  linear_combination e

#print axioms TasakaFour.Column.two_farL
#print axioms TasakaFour.Column.two_farR
#print axioms TasakaFour.Column.far_left
#print axioms TasakaFour.Column.far_right
end
end TasakaFour.Column
