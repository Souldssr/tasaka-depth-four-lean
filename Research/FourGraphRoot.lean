import FourGraphDynkin

/-! # Rooted edge formulas for the ordinary and sign-averaged actions -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

def distance (i : ℕ) : Bi := fun x y => powE i (x-y)

theorem distance_sym : Symmetric distance := fun i x y => powE_swap i y x

theorem even_sym : Symmetric evenShift := by
  intro i x y
  unfold evenShift
  rw [add_comm x y,powE_swap i x y]

theorem distance_base (i : ℕ) (t : ℂ) : distance i 0 t = powE i t := by
  rw [distance,zero_sub,powE_neg]

theorem even_base (i : ℕ) (t : ℂ) : evenShift i 0 t = powE i t := by
  rw [evenShift,zero_add,zero_sub,powE_neg]
  ring

theorem quad_original (a b c d : ℕ) :
    quad distance a b c d 0 = insert a (three b c d) := by
  funext x y z w
  simp only [quad,tri,bi,distance_base]
  rfl

theorem quad_average (a b c d : ℕ) :
    quad evenShift a b c d 0 = fullStep a (fun s t u => evenSum (three b c d) s t u / 4) := by
  have e : tri evenShift b c d 0 = fun s t u => evenSum (three b c d) s t u / 4 := by
    funext s t u
    have f (x y : ℂ) : bi evenShift c d 0 x y = biEven (two c d) x y := by
      rw [← extend_pair,bi,even_base,even_base,even_base]
      unfold extendTwo pairStep mixed
      ring
    simp only [average_triple,tri,f,even_base,evenInsert]
    ring
  funext x y z w
  simp only [quad,e,even_base,fullStep]

theorem at_zero (K : ℕ → Bi) (v : Rows n) (x y z w : ℂ) :
    whole K v 0 x y z w = ∑ i : Head n, ∑ t : Idx (n-i.val),
      (sectionAt v i t : ℂ) * quad K i.val t.a t.b t.c 0 x y z w := by
  rw [whole,← (blocks n).sum_comp,Fintype.sum_sigma]
  rfl

theorem whole_original (v : Rows n) (x y z w : ℂ) :
    whole distance v 0 x y z w = original v x y z w := by
  rw [at_zero,original]
  apply sum_congr rfl
  intro i _
  simp only [quad_original,insert,full,combine_eval,row,mul_add,mul_sub,mul_sum,
    sum_add_distrib,sum_sub_distrib,mul_left_comm]

theorem whole_average (v : Rows n) (x y z w : ℂ) :
    whole evenShift v 0 x y z w = mean (original v) x y z w := by
  rw [at_zero,mean_original]
  apply sum_congr rfl
  intro i _
  simp only [quad_average,fullStep,full,combine_eval,row,evenSum,← sum_add_distrib,
    ← sum_sub_distrib,Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro u _
  ring

#print axioms TasakaFour.EvenRows.Graph.whole_original
#print axioms TasakaFour.EvenRows.Graph.whole_average
end Graph
end
end TasakaFour.EvenRows
