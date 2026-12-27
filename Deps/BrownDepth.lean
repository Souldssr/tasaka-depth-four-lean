import BrownNested

/- Extract depth three from the two-variable generating function. The
   outer variable records depth, the coefficient ring will record weight. -/
namespace BrownThree
noncomputable section
open PowerSeries

section
variable {R : Type*} [CommRing R]

def depthDen (o s : R) : R⟦X⟧ := 1 - C o * X + C s * X^2

def depthInv (o s : R) : R⟦X⟧ := invOfUnit (depthDen o s) 1

theorem depthInv_eq (o s : R) : depthDen o s * depthInv o s = 1 := by
  apply mul_invOfUnit
  simp [depthDen]

theorem depth_three_coeff (o s : R) : coeff 3 (depthInv o s) = o^3 - 2*o*s := by
  let f := depthInv o s
  have h (k : ℕ) :
      coeff k f - o * (if 1 ≤ k then coeff (k-1) f else 0) +
        s * (if 2 ≤ k then coeff (k-2) f else 0) = if k=0 then 1 else 0 := by
    have t := congrArg (coeff k) (depthInv_eq o s)
    rw [depthDen,add_mul,sub_mul,one_mul,mul_assoc,mul_assoc,map_add,map_sub,coeff_C_mul,
      coeff_C_mul,coeff_one,coeff_X_pow_mul',← pow_one (X : R⟦X⟧),coeff_X_pow_mul'] at t
    exact t
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  norm_num at a b c d
  change coeff 3 f = o^3 - 2*o*s
  linear_combination (o^3 - 2*o*s) * a + (o^2-s) * b + o * c + d

end

theorem depth_den_inverse :
    (1 - C oddSeries * X + C cuspSeries * X^2) * depthInv oddSeries cuspSeries = 1 :=
  depthInv_eq _ _

end
end BrownThree
