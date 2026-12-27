import FourJetCode

/-! Exact computations in Z[X] using coefficient lists, interpreted by
Horner evaluation. Keeping trailing zeros avoids any normalization assumptions. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

namespace Jet

abbrev Vec := ℕ → List ℤ

def plus : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | u::a, v::b => (u+v)::plus a b

def prod (a : List ℤ) : List ℤ → List ℤ
  | [] => []
  | b::l => plus (a.map (fun c => b*c)) (0::prod a l)

def dot (b : Vec) (a : Vec) : ℕ → List ℤ
  | 0 => []
  | l+1 => plus (dot b a l) (prod (b l) (a l))

variable (z : ℂ)

theorem cons (a : ℤ) (l : List ℤ) :
    horner (a::l) z = (a:ℂ)+z*horner l z := rfl

theorem nil : horner [] z = 0 := rfl

theorem sum_eval (a b : List ℤ) :
    horner (plus a b) z = horner a z + horner b z := by
  induction a generalizing b with
  | nil => simp [plus,nil]
  | cons u a h =>
    cases b with
    | nil => simp [plus,nil]
    | cons v b =>
      rw [plus,cons,cons,cons,h,Int.cast_add]
      ring

theorem times_eval (a : List ℤ) (b : ℤ) :
    horner (a.map (fun c => b*c)) z = b * horner a z := by
  induction a with
  | nil => simp [nil]
  | cons u a h =>
    rw [List.map_cons,cons,cons,h,Int.cast_mul]
    ring

theorem prod_eval (a b : List ℤ) :
    horner (prod a b) z = horner a z * horner b z := by
  induction b with
  | nil => simp [prod,nil]
  | cons v b h =>
    rw [prod,sum_eval,times_eval,cons,cons,h,Int.cast_zero]
    ring

theorem dot_eval (b a : Vec) (l : ℕ) :
    horner (dot b a l) z = ∑ i ∈ range l, horner (b i) z * horner (a i) z := by
  induction l with
  | zero => simp [dot,nil]
  | succ l h => rw [dot,sum_eval,h,prod_eval,sum_range_succ]

def zero (a : List ℤ) := a.all (fun c => c == 0)
def pos (a : List ℤ) := decide (0 < a.headD 0) && a.all (fun c => decide (0 ≤ c))

theorem vanishes {a : List ℤ} (h : zero a = true) : horner a z = 0 := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    simp only [zero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [cons,h.1,ih h.2]

theorem positive {a : List ℤ} (h : pos a = true) (n : ℕ) :
    horner a (n:ℂ) ≠ 0 := by
  have nn (b : List ℤ) (e : b.all (fun c => decide (0 ≤ c)) = true) :
      0 ≤ horner b (n:ℤ) := by
    induction b with
    | nil => exact le_rfl
    | cons u b ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e
      exact add_nonneg e.1 (mul_nonneg (by omega : 0 ≤ (n:ℤ)) (ih e.2))
  have a' : 0 < horner a (n:ℤ) := by
    cases a with
    | nil => simp [pos] at h
    | cons c b =>
      simp only [pos,List.headD_cons,Bool.and_eq_true,decide_eq_true_eq,List.all_cons] at h
      change 0 < c + (n:ℤ)*horner b (n:ℤ)
      exact add_pos_of_pos_of_nonneg (of_decide_eq_true h.1) (mul_nonneg (by omega : 0 ≤ (n:ℤ)) (nn b h.2.2))
  have v : ((horner a (n:ℤ) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast a'.ne'
  rwa [horner_cast,Int.cast_natCast] at v

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.dot_eval
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.vanishes
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.positive
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
