import FourShift

/-! # Constructing the inverse on powers of the last variable -/
namespace TasakaFour.Mixed
noncomputable section
open BrownThree Finset

def coeff (n i : ℕ) (x y : ℂ) :=
  ((x+y)^(n-i) + (x-y)^(n-i) + ((-x)+y)^(n-i) + ((-x)-y)^(n-i)) *
    (n.choose i : ℂ)/4

theorem expand (n : ℕ) (x y z : ℂ) :
    both (fun _ _ z => z^n) x y z =
      z^n + ∑ i ∈ range n, coeff n i x y * z^i := by
  have p (a : ℂ) : (z+a)^n =
      (∑ i ∈ range n, z^i*a^(n-i)*(n.choose i:ℂ)) + z^n := by
    rw [add_pow,sum_range_succ]
    simp
  unfold both shiftX shiftY
  dsimp only
  rw [add_assoc,show z+x-y=z+(x-y) by ring,show z-x+y=z+(-x+y) by ring,
    show z-x-y=z+(-x-y) by ring,p,p,p,p]
  have r : ∑ i ∈ range n, coeff n i x y * z^i =
      ((∑ i ∈ range n, z^i*(x+y)^(n-i)*(n.choose i:ℂ)) +
      (∑ i ∈ range n, z^i*(x-y)^(n-i)*(n.choose i:ℂ)) +
      (∑ i ∈ range n, z^i*(-x+y)^(n-i)*(n.choose i:ℂ)) +
      (∑ i ∈ range n, z^i*(-x-y)^(n-i)*(n.choose i:ℂ))) / 4 := by
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    unfold coeff
    ring
  rw [r]
  ring

theorem coeff_poly (n i : ℕ) (u v : Four) (a : Poly u) (b : Poly v) :
    Poly (fun t => coeff n i (u t) (v t)) := by
  simp only [coeff,div_eq_mul_inv]
  exact ((((((a.add b).pow _).add ((a.sub b).pow _)).add
    ((a.neg.add b).pow _)).add ((a.neg.sub b).pow _)).mul (.cn _)).mul (.cn _)

theorem lift_pow (n : ℕ) : HasLift (fun _ _ z => z^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have r : HasLift (fun x y z => ∑ i ∈ range n, coeff n i x y * z^i) :=
      HasLift.sum (f := fun i x y z => coeff n i x y * z^i)
        fun i hi => (ih i (mem_range.mp hi)).scale (a := coeff n i) (coeff_poly n i)
    obtain ⟨g,p,e⟩ := r
    refine ⟨fun x y z => z^n - g x y z,fun _ _ _ a b c => (c.pow n).sub (p _ _ _ a b c),?_⟩
    intro x y z
    have r := expand n x y z
    have t := e x y z
    unfold both shiftX shiftY at r t ⊢
    linear_combination r - t

theorem lift_monomial (a : ℂ) (i j k : ℕ) :
    HasLift (fun x y z => a * (x^i * (y^j * z^k))) := by
  have r := (lift_pow k).scale (a := fun x y => a * x^i * y^j)
    (fun u v p q => ((Poly.cn a).mul (p.pow i)).mul (q.pow j))
  simpa only [mul_assoc] using r

#print axioms TasakaFour.Mixed.lift_monomial
end
end TasakaFour.Mixed
