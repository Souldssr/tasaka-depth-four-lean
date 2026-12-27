import FourPairDual

/-! # The skew part of a two-letter null vector is orthogonal to every image -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree Moments
variable {f g : Slice} {n s a b m x i j : ℕ} {q : Rows n}

theorem two_subscript (s : ℕ) (g : Slice) (u : Head s) :
    (∑ v, pairRows s u v * g v.val (s-v.val)) = two g u.val (s-u.val) := by
  rw [two_eq,show u.val+(s-u.val) = s by omega]
  simp only [pairRows,Matrix.of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun v => beta u.val v (s-v)*g v (s-v)) (s+1)

theorem two_annihilates (g : Slice) (e : ∀ a b, a+b=s → two f a b = 0) :
    ∑ u ∈ range (s+1), reflectPair f u (s-u) * two g u (s-u) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun u => reflectPair f u (s-u) * two g u (s-u))]
  simp only [← two_subscript s g,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have t : ∑ u : Head s, reflectPair f u.val (s-u.val) * pairRows s u j = 0 :=
    congrFun (reflect_period s f e) j
  simp only [← mul_assoc,← sum_mul,t,zero_mul]

theorem two_positive (e : ∀ a b, a+b=s → two f a b = 0)
    (h : ∀ a b, a+b=s → f a b - f b a = two g a b - two g b a)
    (v : i+j=s) : f i j = f j i := by
  let D (k : ℕ) := reflectPair f k (s-k) * two g k (s-k)
  have z : ∑ k ∈ range (s+1), D k = 0 := two_annihilates g e
  have r : ∑ k ∈ range (s+1), D (s-k) = 0 := by
    simpa using (sum_range_reflect D (s+1)).trans z
  let w (k : ℕ) := (f k (s-k)-f (s-k) k)^2 / (scale k * scale (s-k))
  have eq : ∑ k ∈ range (s+1), w k = 0 := by
    rw [← show (∑ k ∈ range (s+1), (D k + D (s-k))) = 0 from by
      rw [sum_add_distrib,z,r,zero_add]]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    dsimp [D,w,reflectPair]
    rw [show s-(s-k)=k by omega,mul_comm (scale (s-k)),sq]
    linear_combination ((f k (s-k)-f (s-k) k)/(scale k*scale (s-k))) *
      h k (s-k) (by omega)
  have nn (k : ℕ) (_ : k ∈ range (s+1)) : 0 ≤ w k := by
    dsimp [w,scale]
    positivity
  have zero := (sum_eq_zero_iff_of_nonneg nn).mp eq i (mem_range.mpr (by omega))
  dsimp [w] at zero
  rw [show s-i=j by omega] at zero
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp zero).resolve_right (mul_ne_zero (scale_ne _) (scale_ne _))))

theorem two_disjoint (e : ∀ a b, a+b=s → two f a b = 0)
    (h : ∀ a b, a+b=s → f a b - f b a = two g a b - two g b a)
    (v : i+j=s) : f i j = 0 := by
  have u := e i j v
  rw [two_eq,v,pair_sym (fun _ _ t => two_positive e h t),add_zero] at u
  exact u

#print axioms TasakaFour.Column.two_annihilates
#print axioms TasakaFour.Column.two_disjoint
end
end TasakaFour.Column
