import FourPairCuts

/-! # The intersection of the two row spaces on disjoint pairs -/

namespace TasakaFour
noncomputable section
open Finset LinearMap
variable {k l n : ℕ}

/-- Split at a fixed weight of each pair. -/
def join4 (h : k+l=n) (i : Head k) (j : Head l) : Quad n :=
  ⟨i.val,k-i.val,j.val,l-j.val,by omega⟩

def pairRows (k : ℕ) : Matrix (Head k) (Head k) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + BrownThree.beta u.val v.val (k-v.val)

theorem X_block (h : k+l=n) (r : Rows n) (i : Head k) (j : Head l) :
    (X n).vecMulLinear r (join4 h i j) =
    (pairRows l).vecMulLinear (fun u => r (join4 h i u)) j := by
  change (∑ u, r u * X n u (join4 h i j)) =
    ∑ u, r (join4 h i u) * pairRows l u j
  let ok (u : Quad n) := u.a = i.val ∧ u.b = k-i.val
  classical
  rw [← sum_subset (subset_univ (univ.filter ok)) (by
    intro u _ hu
    have ne : ¬ ok u := fun e => hu <| mem_filter.mpr ⟨mem_univ _,e⟩
    have nz : u ≠ join4 h i j := fun e => ne (e.symm ▸ (show ok (join4 h i j) from ⟨rfl,rfl⟩))
    have ng : ¬ ((join4 h i j).a = u.a ∧ (join4 h i j).b = u.b) :=
      fun e => ne ⟨e.1.symm,e.2.symm⟩
    simp [X,nz,ng])]
  symm
  apply sum_bij (fun u _ => join4 h i u)
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,⟨rfl,rfl⟩⟩
  · exact fun _ _ _ _ e => Fin.ext (congrArg Quad.c e)
  · intro u hu
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hu
    have t := u.total
    let j' : Head l := ⟨u.c,by omega⟩
    refine ⟨j',mem_univ _,?_⟩
    apply Quad.ext
    · exact ha.symm
    · exact hb.symm
    · rfl
    · change l-u.c=u.d
      omega
  · intro u _
    have e : join4 h i u = join4 h i j ↔ u = j :=
      ⟨fun g => Fin.ext (congrArg Quad.c g),congrArg _⟩
    simp only [X,Matrix.of_apply,e,pairRows]
    simp [join4]

theorem first_block (h : k+l=n) (r : Rows n) (i : Head k) (j : Head l) :
    firstOp n r (join4 h i j) =
    (pairRows k).vecMulLinear (fun u => r (join4 h u j)) i := by
  rw [firstOp_eq]
  exact X_block ((Nat.add_comm l k).trans h) (halfTurn n r) j i

theorem join_ext {r s : Rows n}
    (he : ∀ k l : ℕ, ∀ (h : k+l=n) (i : Head k) (j : Head l),
      r (join4 h i j) = s (join4 h i j)) : r = s := by
  funext u
  have h : u.a + u.b + (u.c+u.d) = n := by have := u.total; omega
  let i : Head (u.a+u.b) := ⟨u.a,by omega⟩
  let j : Head (u.c+u.d) := ⟨u.c,by omega⟩
  have e : join4 h i j = u := by apply Quad.ext <;> simp [join4,i,j]
  rw [← e]
  exact he _ _ h i j

theorem glue (f : ∀ (k l : ℕ), k+l=n → Head k → Head l → ℚ) :
    ∃ t : Rows n, ∀ k l, ∀ (h : k+l=n) (i : Head k) (j : Head l),
      t (join4 h i j) = f k l h i j := by
  let t : Rows n := fun u => f (u.a+u.b) (u.c+u.d) (by have := u.total; omega)
    ⟨u.a,by omega⟩ ⟨u.c,by omega⟩
  refine ⟨t,?_⟩
  intro k l h i j
  have gen (a b c d : ℕ) (e : a+b+(c+d)=n) (i' : Head k) (j' : Head l)
      (p : a+b=k) (q : c+d=l) (ia : i'.val=a) (jc : j'.val=c) :
      f (a+b) (c+d) e ⟨a,by omega⟩ ⟨c,by omega⟩ = f k l h i' j' := by
    subst k l
    congr 1
    · exact Fin.ext ia.symm
    · exact Fin.ext jc.symm
  exact gen i.val (k-i.val) j.val (l-j.val) (by omega) i j (by omega) (by omega) rfl rfl

theorem first_X (r : Rows n) :
    firstOp n ((X n).vecMulLinear r) = (X n).vecMulLinear (firstOp n r) := by
  apply join_ext
  intro k l h i j
  simp only [first_block,X_block]
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,
    sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem lift_block {t v : Rows n} (h : k+l=n)
    (e : firstOp n t = (X n).vecMulLinear v) :
    ∃ w : Head k → Head l → ℚ, ∀ i j,
      (pairRows k).vecMulLinear (fun a => (pairRows l).vecMulLinear (w a) j) i =
        firstOp n t (join4 h i j) := by
  let F := (pairRows l).vecMulLinear
  let p := range F
  let G := p.subtype.comp p.subtype.leftInverse
  have fixed (f : Head l → ℚ) : G (F f) = F f :=
    congrArg Subtype.val (leftInverse_apply_of_inj p.ker_subtype (F.rangeRestrict f))
  have vcond (i : Head k) : G (fun j => firstOp n t (join4 h i j)) =
      (fun j => firstOp n t (join4 h i j)) := by
    simp only [e,X_block]
    exact fixed (fun u => v (join4 h i u))
  have lifted (a : Head k) : ∃ b, F b = G (fun j => t (join4 h a j)) :=
    (p.subtype.leftInverse (fun j => t (join4 h a j))).property
  choose w hw using lifted
  refine ⟨w,?_⟩
  intro i j
  change (pairRows k).vecMulLinear (fun a => F (w a) j) i = _
  simp only [hw]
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

theorem lift_disjoint {t v : Rows n} (e : firstOp n t = (X n).vecMulLinear v) :
    ∃ w, firstOp n ((X n).vecMulLinear w) = firstOp n t := by
  choose f hf using fun (k l : ℕ) (h : k+l=n) => lift_block h e
  obtain ⟨w,hw⟩ := glue f
  refine ⟨w,join_ext ?_⟩
  intro k l h i j
  rw [first_block]
  simp only [X_block,hw]
  exact hf k l h i j

end
end TasakaFour
