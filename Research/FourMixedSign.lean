import BrownTorus

/-!
# The product of the four forms with an even number of sign changes

The real part of the product divided by the four coordinates is
nonnegative on the unit torus. Equality forces the product to be
zero. Here the polynomial need only transform by a sign under
each double sign change.
-/
namespace TasakaFour.Mixed
noncomputable section
open BrownThree
open scoped ComplexConjugate

def quart (x : D) := quartic x + 8 * coordProd x
def roots : List Signs := [(-1,-1,-1),(-1,1,1),(1,-1,1),(1,1,-1)]

theorem product (x : D) : factorProduct roots x = quart x := by
  simp only [factorProduct,roots,root,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,quart,quartic,coordProd]
  ring

def Paired (f : Four) : Prop := ∀ a b c d : ℂ,
  f ![a,-b,-c,d] = f ![a,b,c,d] ∧
  f ![a,-b,c,-d] = -f ![a,b,c,d] ∧
  f ![a,b,-c,-d] = -f ![a,b,c,d]

theorem factors {f : Four} (hf : Poly f) (he : Paired f)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → f ![a,b,c,d]=0) :
    ∃ q : Four, Poly q ∧ ∀ x, f x = quart x * q x := by
  have hm (a b c d : ℂ) := (he a b c d).1
  have hn (a b c d : ℂ) := (he a b c d).2.1
  have ho (a b c d : ℂ) := (he a b c d).2.2
  have hv (b c d : ℂ) := hz (-(b+c+d)) b c d (by ring)
  have hall : ∀ s ∈ roots, ∀ x, f (repl (root s x) x) = 0 := by
    intro s hs x
    simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · simpa only [repl,root,neg_one_mul,neg_add] using hv (x 1) (x 2) (x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,ho,neg_eq_zero] using
        hv (x 1) (-x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hn,neg_eq_zero] using
        hv (-x 1) (x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hm] using
        hv (-x 1) (-x 2) (x 3)
  have hsep : (roots.map (fun s => root s testPoint)).Nodup := by
    norm_num [roots,root,testPoint,List.nodup_cons]
  obtain ⟨q,pq,eq⟩ := divide_forms roots hsep hf hall
  exact ⟨q,pq,fun x => by rw [eq,product]⟩

private def orbit (u v w : ℂ) :=
  u*v*w + u*v⁻¹*w⁻¹ + u⁻¹*v*w⁻¹ + u⁻¹*v⁻¹*w -
    2 * (u+u⁻¹+v+v⁻¹+w+w⁻¹) + 8

private theorem inv_conj {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

private theorem unit_im {z : ℂ} (hz : ‖z‖ = 1) (h : 1-z.re=0) : z.im = 0 := by
  have e := Complex.normSq_eq_norm_sq z
  rw [hz,Complex.normSq_apply,show z.re=1 by linarith] at e
  nlinarith

private theorem strict {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ne : orbit u v w ≠ 0) : 0 < (orbit u v w).re := by
  have re : (orbit u v w).re = 4*((1-u.re)*(1-v.re)+(1-w.re)*(1-u.re*v.re)) := by
    unfold orbit
    rw [inv_conj hu,inv_conj hv,inv_conj hw]
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  have im : (orbit u v w).im = -4*u.im*v.im*w.im := by
    unfold orbit
    rw [inv_conj hu,inv_conj hv,inv_conj hw]
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  have a := (Complex.abs_re_le_norm u).trans hu.le
  have b := (Complex.abs_re_le_norm v).trans hv.le
  have c := (Complex.abs_re_le_norm w).trans hw.le
  have ab : u.re*v.re ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul a b (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h1 := mul_nonneg (sub_nonneg.mpr (abs_le.mp a).2) (sub_nonneg.mpr (abs_le.mp b).2)
  have h2 := mul_nonneg (sub_nonneg.mpr (abs_le.mp c).2) (sub_nonneg.mpr ab)
  by_contra! h
  apply ne
  apply Complex.ext
  · rw [Complex.zero_re]
    linarith
  · rcases mul_eq_zero.mp (show (1-u.re)*(1-v.re)=0 by linarith) with e|e
    · simp [im,unit_im hu e]
    · simp [im,unit_im hv e]

set_option maxHeartbeats 1000000 in
theorem positive {x : D} (hx : OnUnit x) (h : quart x ≠ 0) :
    0 < (quart x * conj (coordProd x)).re := by
  let u := x 0*x 1/(x 2*x 3)
  let v := x 0*x 2/(x 1*x 3)
  let w := x 0*x 3/(x 1*x 2)
  have hu : ‖u‖ = 1 := by simp [u,hx 0,hx 1,hx 2,hx 3]
  have hv : ‖v‖ = 1 := by simp [v,hx 0,hx 1,hx 2,hx 3]
  have hw : ‖w‖ = 1 := by simp [w,hx 0,hx 1,hx 2,hx 3]
  have eq : quart x * conj (coordProd x) = orbit u v w := by
    rw [← inv_conj hx.prod]
    have h0 := hx.nz 0
    have h1 := hx.nz 1
    have h2 := hx.nz 2
    have h3 := hx.nz 3
    unfold quart quartic coordProd orbit u v w
    field_simp
    ring
  rw [eq]
  apply strict hu hv hw
  rw [← eq]
  exact mul_ne_zero h (by
    rw [map_ne_zero_iff _ (starRingEnd ℂ).injective]
    exact norm_ne_zero_iff.mp (by rw [hx.prod]; norm_num))

#print axioms TasakaFour.Mixed.factors
#print axioms TasakaFour.Mixed.positive
end
end TasakaFour.Mixed
