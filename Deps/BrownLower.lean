import BrownSlice

/- The interpolation tests are rational linear forms. Rank-nullity on
   the skew tensors yields the period-space dimension lower bound. -/
namespace BrownThree
noncomputable section
open Module LinearMap
open Finset hiding range
variable {n : ℕ}

abbrev Tests (n : ℕ) := Σ k : Fin (n+1), Fin ((k.val+2)/3)

theorem tests_card (n : ℕ) : Fintype.card (Tests n) = countTests n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => (i+2)/3) (n+1)

def ratTwo (i j : ℕ) (x : ℚ) : ℚ :=
  x^(2*(i+1)) + (x-1)^(2*(i+1)) * (x^(2*(j+1))-1)

theorem cast_ratTwo (i j : ℕ) (x : ℚ) : (ratTwo i j x : ℂ) = two i j x 1 := by
  simp only [ratTwo,two,powE,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_one,one_pow,mul_one]

def samples (n : ℕ) : Coeff n →ₗ[ℚ] (Tests n → ℚ) where
  toFun r v :=
    ∑ u ∈ sliceSet n v.1.val, r u *
      (ratTwo u.b u.c ((v.2.val : ℚ)+3) - ratTwo u.c u.b ((v.2.val : ℚ)+3))
  map_add' _ _ := by
    funext v
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' _ _ := by
    funext v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem samples_eval (r : Coeff n) (v : Tests n) :
    (samples n r v : ℂ) = piece r v.1.val ↑((v.2.val : ℚ)+3) 1 := by
  simp only [samples,LinearMap.coe_mk,AddHom.coe_mk,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_sub,cast_ratTwo,piece,iharaTwo]

theorem samples_in_vp (n : ℕ) : ker (samples n) ⊓ skewTail n ≤ vp n := by
  rintro r ⟨hr,hs⟩
  apply vp_of_piece hs
  intro k hk
  apply (piece_alt r k).detect
  intro i
  let v : Tests n := ⟨⟨k,mem_range.mp hk⟩,i⟩
  have e : samples n r v = 0 := congrFun (show samples n r = 0 from hr) v
  have t := samples_eval r v
  rw [e,Rat.cast_zero] at t
  exact t.symm

theorem vp_lower (n : ℕ) : countOS n ≤ finrank ℚ (vp n) := by
  have a := ((samples n).domRestrict (skewTail n)).finrank_range_add_finrank_ker
  rw [restrict_nullity,skewTail_dim] at a
  have b := (LinearMap.range ((samples n).domRestrict (skewTail n))).finrank_le
  rw [finrank_pi,tests_card] at b
  have c := Submodule.finrank_mono (samples_in_vp n)
  omega

end
end BrownThree
