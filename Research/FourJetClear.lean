import FourJetInitial

/-!
# An integral bound for the denominator of a solution of the initial equations

At level r the product of the first r integer multipliers clears all
the differences through that level.  The factor 9 to the power s-r+1
remains in the numerator.
-/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u v : ℕ → ℚ}

def product : ℕ → ℕ
  | 0 => 1
  | i+1 => product i * mult (i+1)

def Multiple (d a : ℚ) : Prop := ∃ z : ℤ, a = d * z

namespace Multiple

theorem zero (d : ℚ) : Multiple d 0 := ⟨0,by simp⟩

theorem add (h : Multiple d a) (k : Multiple d b) : Multiple d (a+b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x+y,by rw [hx,hy,Int.cast_add,mul_add]⟩

theorem sub (h : Multiple d a) (k : Multiple d b) : Multiple d (a-b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x-y,by rw [hx,hy,Int.cast_sub,mul_sub]⟩

theorem scale (h : Multiple d a) (n : ℕ) : Multiple d (n*a) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨n*x,by rw [hx,Int.cast_mul,Int.cast_natCast]; ring⟩

theorem total {w : ℕ → ℚ} (h : ∀ i ∈ range n, Multiple d (w i)) :
    Multiple d (∑ i ∈ range n, w i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact zero _
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => h i (mem_range.mpr (by have := mem_range.mp hi; omega)))).add
      (h n (mem_range.mpr (by omega)))

theorem term (c : ℚ) (i j : ℕ) (h : n ≤ m+1) : Multiple (c*9^n) (offset c m i j) := by
  refine ⟨(9:ℤ)^(m+1-n)*(4^i-4^j),?_⟩
  unfold offset
  push_cast
  rw [← mul_assoc,mul_assoc c ((9:ℚ)^n),← pow_add,show n+(m+1-n)=m+1 by omega]

end Multiple

theorem product_pos (i : ℕ) : 0 < product i := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih => rw [product,mult]; positivity

theorem Initial.clear (p : Initial s v c) (h : r ≤ s) (l : n+r ≤ s+1) :
    ∀ i, i ≤ r → Multiple (c*9^n) ((product r : ℚ) * (v i-v 0)) := by
  induction r with
  | zero =>
    intro i hi
    rw [show i=0 by omega,sub_self,mul_zero]
    exact Multiple.zero _
  | succ r ih =>
    have low := ih (by omega) (by omega)
    intro i hi
    rw [product,Nat.cast_mul]
    rcases eq_or_lt_of_le hi with e|e
    · subst i
      rw [mul_assoc,p r (s-(r+1)) (by omega),mul_add,mul_sum]
      apply Multiple.add
      · exact ((Multiple.term c _ _ (by omega : n ≤ s-(r+1)+1)).scale (mult (r+1))).scale _
      apply Multiple.total
      intro t ht
      have := mem_range.mp ht
      rw [adjustedDiff,mul_left_comm,mul_add (product r : ℚ),bin,
        show v (t+1)-v (r-t)=(v (t+1)-v 0)-(v (r-t)-v 0) by ring,mul_sub]
      exact (((low (t+1) (by omega)).sub (low (r-t) (by omega))).add
        ((Multiple.term c _ _ (by omega : n ≤ s-(r+1)+1)).scale _)).scale _
    rw [mul_comm (product r : ℚ),mul_assoc]
    exact (low i (by omega)).scale _

#print axioms TasakaFour.Column.Jet.Initial.clear
end
end TasakaFour.Column.Jet
