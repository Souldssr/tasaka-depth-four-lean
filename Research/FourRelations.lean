import FourReduction

/-! # The three families of adjacent period relations -/
namespace TasakaFour
noncomputable section
open Finset LinearMap Slots
variable {k l n : ℕ}

private theorem kernel_block {t : Rows n} (h : k+l=n)
    (e : firstOp n ((X n).vecMulLinear t) = 0) :
    ∃ w : Head k → Head l → ℚ, (∀ a, (pairRows l).vecMulLinear (w a) = 0) ∧
      ∀ i j, (pairRows k).vecMulLinear (fun a => w a j) i = firstOp n t (join4 h i j) := by
  let F := (pairRows l).vecMulLinear
  let p := ker F
  let G := p.subtype.comp p.subtype.leftInverse

  have fixed (f : Head l → ℚ) (hf : F f = 0) : G f = f :=
    congrArg Subtype.val (leftInverse_apply_of_inj p.ker_subtype (⟨f,hf⟩ : p))
  have vcond (i : Head k) : G (fun j => firstOp n t (join4 h i j)) =
      (fun j => firstOp n t (join4 h i j)) := by
    apply fixed
    funext j
    change (pairRows l).vecMulLinear _ j = 0
    rw [← X_block,← first_X,e]
    rfl
  refine ⟨fun a => G (fun j => t (join4 h a j)),fun a =>
    (p.subtype.leftInverse (fun j => t (join4 h a j))).property,?_⟩
  intro i j
  have asSum : (fun j => firstOp n t (join4 h i j)) =
      ∑ a, pairRows k a i • (fun j => t (join4 h a j)) := by
    funext b
    rw [first_block]
    simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [← congrFun (vcond i) j]
  rw [asSum,map_sum]
  simp only [map_smul,Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]


theorem split_AX {t : Rows n} (h : firstOp n ((X n).vecMulLinear t) = 0) :
    ∃ a d : Rows n, Front a ∧ (X n).vecMulLinear d = 0 ∧ t = a+d := by
  choose f hf hg using fun (k l : ℕ) (e : k+l=n) => kernel_block e h
  obtain ⟨d,hd⟩ := glue f
  have eq : firstOp n d = firstOp n t := by
    apply join_ext
    intro k l e i j
    rw [first_block]
    simp only [hd]
    exact hg k l e i j
  refine ⟨t-d,d,first_zero_iff.mp (by rw [map_sub,eq,sub_self]),join_ext ?_,
    (sub_add_cancel _ _).symm⟩
  intro k l e i j
  rw [X_block]
  simp only [hd]
  exact congrFun (hf k l e i) j

theorem split_BD {r : Rows n} (h : C₃tail n r = 0) :
    ∃ b d : Rows n, Middle b ∧ (X n).vecMulLinear d = 0 ∧ r = b+d := by
  obtain ⟨b,hb,e⟩ := lift_middle (r := (X n).vecMulLinear r) h
  exact ⟨b,r-b,hb,by rw [map_sub,e,sub_self],by abel⟩

def relations (n : ℕ) : Submodule ℚ (Rows n) := firstSpace n ⊔ ker (C₃tail n)

theorem mem_relations {r : Rows n} : r ∈ relations n ↔
    ∃ a b d : Rows n, Front a ∧ Middle b ∧ (X n).vecMulLinear d = 0 ∧ r = a+b+d := by
  constructor
  · intro hr
    obtain ⟨a,ha,x,hx,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨b,d,hb,hd,h⟩ := split_BD hx
    exact ⟨a,b,d,first_zero_iff.mp ha,hb,hd,by rw [h,add_assoc]⟩
  · rintro ⟨a,b,d,ha,hb,hd,rfl⟩
    rw [add_assoc]
    refine Submodule.mem_sup.mpr ⟨a,first_zero_iff.mpr ha,b+d,?_,rfl⟩
    change (Y n).vecMulLinear ((X n).vecMulLinear (b+d)) = 0
    rw [map_add,hd,add_zero,hb.XY]

theorem front_mem {a : Rows n} (h : Front a) : a ∈ relations n :=
  Submodule.mem_sup_left (show a ∈ firstSpace n from first_zero_iff.mpr h)

theorem tail_mem {v : Rows n} (h : C₃tail n v = 0) : v ∈ relations n :=
  Submodule.mem_sup_right (show v ∈ ker (C₃tail n) from h)

theorem outer_mem {r : Rows n} (e : firstOp n ((X n).vecMulLinear r) = 0) :
    r ∈ relations n := by
  obtain ⟨a,d,ha,hd,rfl⟩ := split_AX e
  exact (relations n).add_mem (front_mem ha)
    (tail_mem (by simp only [C₃tail,comp_apply,hd,map_zero]))

theorem relations_iff_image {w : Rows n} : w ∈ relations n ↔
    ∃ a : Rows n, Front a ∧ C₃tail n w = (Z n - 1).vecMulLinear a := by
  constructor
  · intro h
    obtain ⟨a,ha,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    have e := front_neg (first_zero_X (first_zero_iff.mp ha))
    refine ⟨_,e,?_⟩
    rw [sign_on_front e,map_add,mem_ker.mp hv,add_zero,map_neg,neg_neg]
    rfl
  · rintro ⟨a,ha,he⟩
    rw [sign_on_front ha] at he
    have h : (Y n).vecMulLinear ((X n).vecMulLinear w + a) = 0 := by
      rw [map_add]
      change C₃tail n w + _ = 0
      rw [he,neg_add_cancel]
    obtain ⟨b,hb,eg⟩ := lift_middle h
    have hx : firstOp n ((X n).vecMulLinear (w-b)) = 0 := by
      rw [map_sub,eg,sub_add_cancel_left,map_neg,first_zero_iff.mpr ha,neg_zero]
    rw [← sub_add_cancel w b]
    exact (relations n).add_mem (outer_mem hx) (tail_mem hb.XY)

theorem relations_le (n : ℕ) : relations n ≤ ker (C₄ n) := by
  intro w hw
  obtain ⟨a,ha,e⟩ := relations_iff_image.mp hw
  change (Z n).vecMulLinear (C₃tail n w) = 0
  rw [e,ha.image]

#print axioms TasakaFour.relations_iff_image
end
end TasakaFour
