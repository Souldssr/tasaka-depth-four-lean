import BrownTest

/- Passing from the even, positive coefficient tests to all variables.
   The missing signs give a polynomial with a nonzero period, hence a
   constant; oddness then kills the constant. -/
namespace BrownThree
noncomputable section
open Module Finset
variable {d n : ℕ} {q : Q3} {l : Dual ℚ Tri}

def Kills (n : ℕ) (l : Dual ℚ Tri) : Prop :=
  ∀ i j k : ℕ, i+j+k=n → l (toSides (iharaThree i j k)) = 0

theorem Kills.even (h : Kills n l) (u : Idx (2*(n+3))) (ha : Even u.a) (hb : Even u.b) :
    l (nested (plain u.a u.b u.c)) = 0 := by
  by_cases e : u.a=0 ∨ u.b=0 ∨ u.c=0
  · rw [nested_boundary e,map_zero]
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have := u.total
  have k : u.c = 2*(u.c/2-1+1) := by omega
  have t := h (i-1) (j-1) (u.c/2-1) (by omega)
  rw [← nested_plain,← k,show 2*(i-1+1)=u.a by omega,show 2*(j-1+1)=u.b by omega] at t
  exact t

theorem Kills.test (h : Kills n l) (x y z : ℚ) :
    l (nested (radical (2*(n+3)) x y z)) + l (nested (radical (2*(n+3)) (-x) y z)) +
    (l (nested (radical (2*(n+3)) x (-y) z)) +
      l (nested (radical (2*(n+3)) (-x) (-y) z))) = 0 := by
  simp only [radical_eq,plainMap_sum,map_sum,map_smul,smul_eq_mul,← sum_add_distrib]
  apply sum_eq_zero
  intro u _
  rcases Nat.even_or_odd u.a with ha|ha
  · rcases Nat.even_or_odd u.b with hb|hb
    · simp only [h.even u ha hb,mul_zero,add_zero]
    · simp only [expCoeffs,hb.neg_pow]
      ring
  · simp only [expCoeffs,ha.neg_pow]
    ring

theorem homogeneous_defect (hp : H d q) : H d (defect q) := by
  have a := hp.sub (hp.comp H.xx H.zz H.yy)
  have b : H d (cycQ q) :=
    (a.add (a.comp H.xx (H.zz.sub H.yy) H.yy.neg)).add (a.comp H.xx H.zz.neg (H.yy.sub H.zz))
  exact b.add (b.comp H.xx.neg H.yy H.zz)

theorem defect_zero (hp : H d q) (ho : ∀ x y z, defect q x (-y) z = -defect q x y z) :
    defect q = 0 := by
  have per (x y z : ℚ) : defect q x (y+z) z = defect q x y z := by
    have c : defect q x (y+z) z = defect q x (-z) y := by
      unfold defect cycQ
      ring_nf
    rw [c,ho]
    unfold defect cycQ
    ring
  funext x y z
  have h := ((homogeneous_defect hp).comp H.zz H.xx H.yy).period
    (fun a b c => per c a b) y z x
  change defect q x y z = defect q x 0 z at h
  have h0 := ho x 0 z
  rw [neg_zero] at h0
  change defect q x y z = 0
  linear_combination h + h0/2

theorem Kills.defect_zero (h : Kills n l) (e : polar (2*(n+3)) l = q)
    (hq : Quad q) (hp : H (2*(n+3)) q) : defect q = 0 := by
  apply BrownThree.defect_zero hp
  intro x y z
  have t := h.test x y z
  simp only [polar_nested e hq] at t
  unfold defect
  linear_combination t/8

end
end BrownThree
