import FourCrossMoment

/-!
# The first Bianchi identity and double brackets

The tensor q([a,b][c,d]) is alternating within each pair. Once it is
symmetric between pairs, its cyclic sum is a four-form.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}

def cycle (f : Tensor) (a b c d : ℕ) : ℚ :=
  both f a b c d + both f a c d b + both f a d b c

def Bianchi (f : Tensor) : Prop := ∀ a b c d, cycle f a b c d = 0

theorem both_first (f : Tensor) (a b c d : ℕ) :
    both f a b c d = - both f b a c d := by unfold both; ring
theorem both_last (f : Tensor) (a b c d : ℕ) :
    both f a b c d = - both f a b d c := by unfold both; ring

theorem both_swap (e : PairZero f) (a b c d : ℕ) :
    both f a b c d = both f c d a b := sub_eq_zero.mp ((pair_iff f).mp e a b c d)

theorem cycle_last (f : Tensor) (a b c d : ℕ) :
    cycle f a b c d = - cycle f a b d c := by unfold cycle both; ring

theorem cycle_rot (f : Tensor) (a b c d : ℕ) :
    cycle f a b c d = cycle f a c d b := by unfold cycle; ring

theorem cycle_first (e : PairZero f) (a b c d : ℕ) :
    cycle f a b c d = - cycle f b a c d := by
  unfold cycle
  rw [both_swap e b c d a,both_swap e b d a c]
  unfold both
  ring

theorem bianchi_sorted (e : PairZero f)
    (z : ∀ a b c d, a < b → b < c → c < d → cycle f a b c d = 0) : Bianchi f := by
  have sort (a b : ℕ) : ∀ c d, b ≤ c → b ≤ d → a ≤ b → cycle f a b c d = 0 := by
    have h (c d : ℕ) (l : b≤c) (r : c≤d) (t : a≤b) : cycle f a b c d = 0 := by
      rcases t.eq_or_lt with rfl|s
      · exact neg_eq_self.mp (cycle_first e a a c d).symm
      rcases l.eq_or_lt with rfl|l
      · rw [cycle_rot,cycle_rot]
        exact neg_eq_self.mp (cycle_last f a d b b).symm
      rcases r.eq_or_lt with rfl|r
      · exact neg_eq_self.mp (cycle_last f a b c c).symm
      exact z _ _ _ _ s l r
    intro c d l r t
    rcases le_total c d with g|g
    · exact h _ _ l g t
    rw [cycle_last,h _ _ r g t,neg_zero]
  have one (a b c d : ℕ) (m : a≤b ∧ a≤c ∧ a≤d) : cycle f a b c d = 0 := by
    rcases (show b≤c ∧ b≤d ∨ c≤d ∧ c≤b ∨ d≤b ∧ d≤c by omega) with h|h|h
    · exact sort a b c d h.1 h.2 m.1
    · rw [cycle_rot]
      exact sort a c d b h.1 h.2 m.2.1
    rw [cycle_rot,cycle_rot]
    exact sort a d b c h.1 h.2 m.2.2
  intro a b c d
  rcases (show a≤b ∧ a≤c ∧ a≤d ∨ b≤a ∧ b≤c ∧ b≤d ∨ c≤a ∧ c≤b ∧ c≤d ∨
      d≤a ∧ d≤b ∧ d≤c by omega) with h|h|h|h
  · exact one a b c d h
  · rw [cycle_first e,one _ _ _ _ h,neg_zero]
  · rw [cycle_rot,cycle_first e,one _ _ _ _ (by omega),neg_zero]
  rw [cycle_rot,cycle_rot,cycle_first e,one _ _ _ _ h,neg_zero]

/-- A single free slot at a=b=0, one for each 0 < c<d. -/
def read (n : ℕ) : Module.End ℚ (Rows n) where
  toFun q u :=
    if u.a < u.b then cycle (values q) u.a u.b u.c u.d
    else if u.d≤u.a then cross (values q) u.b u.a u.c u.d
    else if u.a=0 then values q 0 0 u.c u.d - values q 0 0 u.d u.c
    else cross (values q) u.b u.c u.a u.d
  map_add' p q := by
    funext u
    simp only [Pi.add_apply]
    split_ifs <;> simp only [cycle,cross,both,values_add] <;> ring
  map_smul' c q := by
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split_ifs <;> simp only [cycle,cross,both,values_smul] <;> ring

theorem both_off {a b c d : ℕ} (h : a+b+c+d≠n) :
    both (values q) a b c d = 0 := by
  rw [both,off_weight _ _ _ _ _ h,off_weight _ b a c d (by omega),
    off_weight _ a b d c (by omega),off_weight _ b a d c (by omega)]
  ring

theorem cross_off {a b c d : ℕ} (h : a+b+c+d≠n) :
    cross (values q) a b c d = 0 := by
  rw [cross,both_off h,both_off (by omega),sub_zero]

def ReadZero (q : Rows n) : Prop :=
  ∀ u : Quad n, u.b < u.c → u.c < u.d → read n q u = 0

theorem order_cross (r : ReadZero q) (a b c d : ℕ) (ab : a < b) (cd : c < d)
    (ac : a≤c) (pos : 0 < c) : cross (values q) a b c d = 0 := by
  by_cases wt : a+b+c+d=n
  case neg => exact cross_off wt
  by_cases h : b < d
  · have e := r ⟨c,a,b,d,by omega⟩ ab h
    simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (by omega : ¬c < a),
      ite_eq_right (by omega : ¬d≤c),ite_eq_right pos.ne'] using e
  rcases ac.eq_or_lt with rfl|l
  · rcases lt_or_eq_of_le (not_lt.mp h) with lt|eq
    · rw [cross_swap]
      have e := r ⟨a,a,d,b,by omega⟩ cd lt
      simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (lt_irrefl a),
        ite_eq_right (by omega : ¬b≤a),ite_eq_right pos.ne',neg_eq_zero] using e
    subst d
    exact neg_eq_self.mp (cross_swap (values q) a b a b).symm
  have e := r ⟨b,a,c,d,by omega⟩ l cd
  simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (by omega : ¬b < a),
    ite_eq_left (not_lt.mp h)] using e

#print axioms TasakaFour.Column.Curvature.bianchi_sorted
#print axioms TasakaFour.Column.Curvature.order_cross

end
end TasakaFour.Column.Curvature
