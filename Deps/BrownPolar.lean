import BrownMultinomial

/- Linear polarizations on the (possibly infinite dimensional) ambient
   space of functions, obtained by extending coefficient extraction. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {d : ℕ} {p : Q3}

def polar (d : ℕ) : Dual ℚ Tri →ₗ[ℚ] Q3 where
  toFun l x y z := l (radical d x y z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem H.polarize (hp : H d p) : ∃ l, polar d l = p := by
  obtain ⟨g,hg⟩ := (plainMap d).exists_leftInverse_of_injective
    (ker_eq_bot.mpr plainMap_inj)
  have inv (r : Coeff d) : g (plainMap d r) = r :=
    DFunLike.congr_fun hg r
  induction hp with
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ ha hb =>
    obtain ⟨l,rfl⟩ := ha
    obtain ⟨m,rfl⟩ := hb
    exact ⟨l+m,map_add _ _ _⟩
  | atom a b c t h =>
    let u : Idx d := ⟨a,b,c,h⟩
    let f : Dual ℚ (Coeff d) := LinearMap.proj u
    refine ⟨(t / multi u) • (f.comp g),?_⟩
    funext x y z
    change t / multi u * g (radical d x y z) u = t * (x^a * (y^b * z^c))
    rw [radical_eq,inv]
    change t / multi u * (multi u * (x^a * (y^b * z^c))) = _
    rw [← mul_assoc,div_mul_cancel₀ t (multi_ne u)]

theorem polar_lift {V : Type} [AddCommGroup V] [Module ℚ V] (m : V →ₗ[ℚ] Q3)
    (hm : ∀ r, H d (m r)) : ∃ g : V →ₗ[ℚ] Dual ℚ Tri, ∀ r, polar d (g r) = m r := by
  let f := (polar d).rangeRestrict
  have hs : Function.Surjective f := by
    rintro ⟨v,g,rfl⟩
    exact ⟨g,rfl⟩
  obtain ⟨s,hs'⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let b := m.codRestrict (range (polar d)) (fun r => (hm r).polarize)
  refine ⟨s.comp b,fun r => ?_⟩
  have h : f (s (b r)) = b r := DFunLike.congr_fun hs' (b r)
  exact congrArg Subtype.val h

end
end BrownThree
