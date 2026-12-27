import BrownInsertion
import BrownIndex

/- Coefficient-by-coefficient comparison with the two factors in Brown's matrix. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

def mon (v : Idx n) : Tri := fun x y z => powE v.a x * (powE v.b y * powE v.c z)
def row (u : Idx n) : Tri := three u.a u.b u.c

private theorem cast_cond (p : Prop) [Decidable p] (q : ℚ) :
    ((if p then q else 0 : ℚ) : ℂ) = if p then (q : ℂ) else 0 := by
  split <;> simp

theorem u_expand (u : Idx n) (x y : ℂ) :
    pos2 (two u.b u.c) x y =
      ∑ v : Idx n, (U n u v : ℂ) * mon2 v.b v.c x y := by
  rw [pos2_two,correction_sum]
  simp only [U,Matrix.of_apply,Rat.cast_add,cast_cond,Rat.cast_one,add_mul,ite_mul,
    zero_mul,one_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [sum_first _ _ _ u.total (fun _ b c => (beta u.b b c : ℂ) * mon2 b c x y)]
  rfl

theorem w_expand (u : Idx n) (x y z : ℂ) :
    reduced u.a (mon2 u.b u.c) x y z =
      ∑ v : Idx n, (W n u v : ℂ) * mon v x y z := by
  rw [reduced_mono,correction_sum,correction_sum,sum_mul,mul_sum]
  simp only [W,Matrix.of_apply,Rat.cast_add,cast_cond,Rat.cast_one,add_mul,ite_mul,
    zero_mul,one_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,mon]
  have hh : u.b + u.a + u.c = n := by rw [add_comm u.b]; exact u.total
  rw [sum_last _ _ _ u.total
        (fun a b c => (beta u.a a b : ℂ) * (powE a x * (powE b y * powE c z))),
      sum_first _ _ _ hh
        (fun a b c => (beta u.a b c : ℂ) * (powE a x * (powE b y * powE c z)))]
  simp only [mul_assoc,mul_left_comm]

theorem projected_row (u : Idx n) (x y z : ℂ) :
    pos3 (row u) x y z =
      ∑ v : Idx n, (brownC n u v : ℂ) * mon v x y z := by
  have e : pos2 (two u.b u.c) =
      (fun s t => ∑ v : Idx n, (U n u v : ℂ) * mon2 v.b v.c s t) :=
    funext fun s => funext (u_expand u s)
  unfold row three
  rw [pos_insert u.a (double_two u.b u.c),e,
      reduced_sum univ u.a (fun v => (U n u v : ℂ)) (fun v => mon2 v.b v.c)]
  simp only [brownC,Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul,sum_mul]
  rw [sum_comm (s := univ) (t := univ)]
  apply sum_congr rfl
  intro v _
  by_cases h : v.a = u.a
  · rw [← h,w_expand,mul_sum]
    simp only [mul_assoc]
  · have ne : u ≠ v := fun e => h (congrArg Idx.a e.symm)
    have zero : U n u v = 0 := by simp [U,ne,h]
    simp [zero]

end
end BrownThree
