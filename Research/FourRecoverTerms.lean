import FourMaxSwap

/-!
# Splitting the column equation into the three adjacent differences

All operators in this file are on columns. We take raw differences,
without a factor of one half, so a difference applied twice is twice
the original difference.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}

def front (n : ℕ) : Module.End ℚ (Rows n) := LinearMap.id - Slots.A n
def middle (n : ℕ) : Module.End ℚ (Rows n) := LinearMap.id - Slots.B n
def back (n : ℕ) : Module.End ℚ (Rows n) := LinearMap.id - lastFlip n

theorem front_at (q : Rows n) (a b c d : ℕ) :
    values (front n q) a b c d = values q a b c d - values q b a c d := by
  by_cases ht : a+b+c+d=n
  · rw [values,dite_eq_left ht,values,dite_eq_left ht,values,dite_eq_left (by omega : b+a+c+d=n)]
    rfl
  rw [off_weight _ _ _ _ _ ht,off_weight q _ _ _ _ ht,off_weight q b a c d (by omega),sub_zero]

theorem middle_at (q : Rows n) (a b c d : ℕ) :
    values (middle n q) a b c d = values q a b c d - values q a c b d := by
  by_cases ht : a+b+c+d=n
  · rw [values,dite_eq_left ht,values,dite_eq_left ht,values,dite_eq_left (by omega : a+c+b+d=n)]
    rfl
  rw [off_weight _ _ _ _ _ ht,off_weight q _ _ _ _ ht,off_weight q a c b d (by omega),sub_zero]

theorem back_at (q : Rows n) (a b c d : ℕ) :
    values (back n q) a b c d = values q a b c d - values q a b d c := by
  by_cases ht : a+b+c+d=n
  · rw [values,dite_eq_left ht,values,dite_eq_left ht,values,dite_eq_left (by omega : a+b+d+c=n)]
    rfl
  rw [off_weight _ _ _ _ _ ht,off_weight q _ _ _ _ ht,off_weight q a b d c (by omega),sub_zero]

theorem front_twice (q : Rows n) : front n (front n q) = front n q + front n q := by
  funext u
  rw [← values_at (front n (front n q)) u,← values_at (front n q + front n q) u,values_add]
  simp only [front_at]
  ring

theorem middle_twice (q : Rows n) : middle n (middle n q) = middle n q + middle n q := by
  funext u
  rw [← values_at (middle n (middle n q)) u,← values_at (middle n q + middle n q) u,values_add]
  simp only [middle_at]
  ring

theorem front_back (q : Rows n) : back n (front n q) = front n (back n q) := by
  funext u
  rw [← values_at (back n (front n q)) u,← values_at (front n (back n q)) u]
  simp only [front_at,back_at]
  ring

def correct (a s : ℕ) (g : Slice) : ℚ := -pair a s g / 2

theorem correct_diff (a s : ℕ) (g : Slice) :
    correct a s (fun i j => g i j - g j i) = -pair a s g := by
  rw [correct,pair_skew,pair_skew,← sum_neg_distrib,← sum_neg_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem correct_sub (a s : ℕ) (f g : Slice) :
    correct a s (fun i j => f i j - g i j) = correct a s f - correct a s g := by
  simp only [correct,pair,mul_sub,sum_sub_distrib]
  ring

theorem correct_add (a s : ℕ) (f g : Slice) :
    correct a s (fun i j => f i j + g i j) = correct a s f + correct a s g := by
  simp only [correct,pair,mul_add,sum_add_distrib]
  ring

theorem correct_mul (a s : ℕ) (c : ℚ) (f : Slice) :
    correct a s (fun i j => c*f i j) = c*correct a s f := by
  simp only [correct,pair,mul_left_comm _ c,← mul_sum]
  ring

def leftTerm (n : ℕ) : Module.End ℚ (Rows n) where
  toFun p u := correct u.a (u.a+u.b) (fun i j => values p i j u.c u.d)
  map_add' p q := by funext u; simp only [values_add,Pi.add_apply,correct_add]
  map_smul' c p := by funext u; simp only [values_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,correct_mul]

def midTerm (n : ℕ) : Module.End ℚ (Rows n) where
  toFun p u := correct u.a (u.a+u.c) (fun i j => values p u.b i j u.d)
  map_add' p q := by funext u; simp only [values_add,Pi.add_apply,correct_add]
  map_smul' c p := by funext u; simp only [values_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,correct_mul]

def rightTerm (n : ℕ) : Module.End ℚ (Rows n) where
  toFun p u := correct u.a (u.a+u.d) (fun i j => values p u.b u.c i j)
  map_add' p q := by funext u; simp only [values_add,Pi.add_apply,correct_add]
  map_smul' c p := by funext u; simp only [values_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,correct_mul]

theorem back_left (q : Rows n) : back n (leftTerm n q) = leftTerm n (back n q) := by
  funext u
  change correct u.a (u.a+u.b) (fun i j => values q i j u.c u.d) -
    correct u.a (u.a+u.b) (fun i j => values q i j u.d u.c) =
    correct u.a (u.a+u.b) (fun i j => values (back n q) i j u.c u.d)
  simp only [back_at,correct_sub]

theorem fix_iff (q : Rows n) :
    Vanishes (Z n) q ↔
    q = leftTerm n (front n q) + midTerm n (middle n q) + rightTerm n (back n q) := by
  have e : (Z n).mulVecLin q =
      q - (leftTerm n (front n q) + midTerm n (middle n q) + rightTerm n (back n q)) := by
    funext u
    rw [← values_at ((Z n).mulVecLin q) u,column_Z _ _ _ _ _ u.total]
    simp only [values_at,Pi.sub_apply,Pi.add_apply,leftTerm,midTerm,rightTerm,
      LinearMap.coe_mk,AddHom.coe_mk,front_at,middle_at,back_at,correct_diff]
    ring
  rw [vanishes_iff,e,sub_eq_zero]

#print axioms TasakaFour.Column.Recovery.fix_iff

end
end TasakaFour.Column.Recovery
