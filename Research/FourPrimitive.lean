import FourRelations

/-! # Reduction to simultaneous unshuffle zero -/

namespace TasakaFour
noncomputable section
open Finset LinearMap Slots BrownThree
variable {n : ℕ}

def backward (n : ℕ) : Quad n ≃ Quad n where
  toFun u := ⟨u.d,u.c,u.b,u.a,by have := u.total; omega⟩
  invFun u := ⟨u.d,u.c,u.b,u.a,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def revOp (n : ℕ) := perm (backward n)

theorem form_rev (r : Rows n) (x y z w : ℂ) :
    form (revOp n r) x y z w = form r w z y x := by
  unfold form
  rw [← (backward n).sum_comp (fun u => (r u : ℂ) *
    (powE u.a w * (powE u.b z * (powE u.c y * powE u.d x))))]
  apply sum_congr rfl
  intro u _
  change (r (backward n u) : ℂ) * _ = _
  dsimp only [backward,Equiv.coe_fn_mk]
  ring

theorem Middle.reverse {r : Rows n} (h : Middle r) : Middle (revOp n r) := by
  intro t x y z
  rw [form_rev,form_rev,form_rev]
  linear_combination -h z x y t + h.skew z y x t - h.skew z y (y-x) t +
    h.skew z x (y-x) t

theorem first_reverse {r : Rows n} (h : (X n).vecMulLinear r = 0) :
    Front (revOp n r) := by
  intro x y z w
  rw [form_rev,form_rev,form_rev]
  have a := last_rel_of_X h w z
  have b := a.step (by simp [form]) y x
  unfold L at b
  linear_combination b + a.skew (by simp [form]) (y-x) x

theorem rev_tail_mem {r : Rows n} (h : C₃tail n r = 0) :
    revOp n r ∈ relations n := by
  obtain ⟨b,d,hb,hd,rfl⟩ := split_BD h
  rw [map_add]
  exact (relations n).add_mem (tail_mem hb.reverse.XY) (front_mem (first_reverse hd))

theorem flipped_outer {r : Rows n} (e : firstOp n ((X n).vecMulLinear r) = 0) :
    A n r ∈ relations n := by
  apply outer_mem
  rw [← A_X]
  have h : A n ((X n).vecMulLinear r) = -(X n).vecMulLinear r :=
    (first_zero_iff.mp e).skew
  rw [h,map_neg,e,neg_zero]

def Primitive (r : Rows n) : Prop := cut n r = 0 ∧ pairs n r = 0

/-- The four-letter Dynkin operator in unshuffle form. -/
def dynkin (r : Rows n) : Rows n :=
  (4:ℚ) • r - (3:ℚ) • cut n r + (2:ℚ) • A n (pairs n r) - revOp n (cut n r)

theorem pairs_apply (r : Rows n) (u : Quad n) :
    pairs n r u =
      r u + (r (switch23 n u) + r (tailCycle n u)) +
      (r (half n u) + (r (switch23 n (half n u)) + r (tailCycle n (half n u)))) := rfl

theorem revOp_apply (r : Rows n) (u : Quad n) : revOp n r u = r (backward n u) := rfl
theorem A_apply (r : Rows n) (u : Quad n) : A n r u = r (flip n u) := rfl

set_option maxHeartbeats 2000000 in
theorem dynkin_primitive (r : Rows n) : Primitive (dynkin r) := by
  constructor <;> funext v <;>
    simp only [pairs_apply,cut_apply,dynkin,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      Pi.zero_apply,smul_eq_mul,revOp_apply,A_apply,backward,flip,push3,push4,switch23,
      tailCycle,half,Equiv.coe_fn_mk] <;> ring!

theorem dynkin_mod {r : Rows n} (h : C₄ n r = 0) :
    (4:ℚ) • r - dynkin r ∈ relations n := by
  have h1 : C₃tail n (cut n r) = 0 := by rw [← cut_C₄,h,map_zero]
  have h2 : firstOp n ((X n).vecMulLinear (pairs n r)) = 0 := by
    rw [← pairs_C₄,h,map_zero]
  have eq : (4:ℚ) • r - dynkin r = (3:ℚ) • cut n r -
      (2:ℚ) • A n (pairs n r) + revOp n (cut n r) := by
    unfold dynkin
    abel
  rw [eq]
  exact (relations n).add_mem ((relations n).sub_mem
    ((relations n).smul_mem _ (tail_mem h1)) ((relations n).smul_mem _ (flipped_outer h2)))
    (rev_tail_mem h1)

/-- The remaining test concerns only tensors killed by both unshuffles. -/
def PrimitiveTest (n : ℕ) : Prop :=
  ∀ r : Rows n, Primitive r → C₄ n r = 0 → r ∈ relations n

theorem brown_iff_primitive (n : ℕ) : ker (C₄ n) = relations n ↔ PrimitiveTest n := by
  constructor
  · intro h r _ hr
    rw [← h]
    exact hr
  · intro f
    refine le_antisymm ?_ (relations_le n)
    intro r hr
    have h := dynkin_mod (mem_ker.mp hr)
    have hc : C₄ n (dynkin r) = 0 := by
      have hx := mem_ker.mp (relations_le n h)
      rw [map_sub,map_smul,mem_ker.mp hr,smul_zero,zero_sub,neg_eq_zero] at hx
      exact hx
    have hi := (relations n).add_mem h (f _ (dynkin_primitive r) hc)
    rw [sub_add_cancel] at hi
    have hu := (relations n).smul_mem (4⁻¹:ℚ) hi
    simpa only [inv_smul_smul₀ (by norm_num : (4:ℚ) ≠ 0)] using hu

def Onto (n : ℕ) : Prop := ∀ r : Rows n, (Z n).vecMulLinear r = 0 →
    ∃ a : Rows n, Front a ∧ (Z n - 1).vecMulLinear a = r

theorem onto_iff_brown (n : ℕ) : Onto n ↔ ker (C₄ n) = relations n := by
  constructor
  · intro s
    refine le_antisymm ?_ (relations_le n)
    intro w h
    obtain ⟨a,ha,e⟩ := s (C₃tail n w) h
    exact relations_iff_image.mpr ⟨a,ha,e.symm⟩
  · intro he r h
    obtain ⟨a,w,ha,hw,e⟩ := reduce_Z h
    have hv : w ∈ relations n := by rw [← he]; exact hw
    obtain ⟨b,hb,hg⟩ := relations_iff_image.mp hv
    exact ⟨a+b,front_add ha hb,by rw [map_add,← hg,← e]⟩

theorem onto_iff_primitive (n : ℕ) : Onto n ↔ PrimitiveTest n :=
  (onto_iff_brown n).trans (brown_iff_primitive n)

#print axioms TasakaFour.onto_iff_primitive
end
end TasakaFour
