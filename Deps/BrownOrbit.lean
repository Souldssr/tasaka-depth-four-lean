import BrownIhara

/- Write the nested Ihara bracket in the four side coordinates
   a, b, c, -(a+b+c). The two zero-exponent cases matter for polarization. -/
namespace BrownThree
noncomputable section
open LinearMap

def toSides : Tri →ₗ[ℚ] Tri where
  toFun := sharp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def turn : Tri →ₗ[ℚ] Tri where
  toFun v a b c := v b c (-(a+b+c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def skip : Tri →ₗ[ℚ] Tri where
  toFun v a b c := v a c (-(a+b+c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orbitSum : Tri →ₗ[ℚ] Tri :=
  LinearMap.id + turn + turn.comp turn + turn.comp (turn.comp turn)

def orbitDiff : Tri →ₗ[ℚ] Tri := orbitSum - orbitSum.comp skip

def altSides : Tri →ₗ[ℚ] Tri where
  toFun v a b c := v a b c - v a c b + (v a c (-(b+c)) - v a (-(b+c)) c) +
    (v a (-(b+c)) b - v a b (-(b+c)))
  map_add' _ _ := by
    funext a b c
    simp only [Pi.add_apply]
    ring
  map_smul' _ _ := by
    funext a b c
    simp only [RingHom.id_apply,Pi.smul_apply,smul_sub,smul_add]

def nested : Tri →ₗ[ℚ] Tri := orbitDiff.comp altSides

def plain (i j k : ℕ) : Tri := fun x y z => x^i * (y^j * z^k)

theorem orbitDiff_apply (v : Tri) (a b c : ℂ) :
    orbitDiff v a b c = (v a b c + v b c (-(a+b+c)) + v c (-(a+b+c)) a +
      v (-(a+b+c)) a b) - (v a c (-(a+b+c)) + v b (-(a+b+c)) a + v c a b +
      v (-(a+b+c)) b c) := by
  simp only [orbitDiff,orbitSum,comp_apply,id_apply,LinearMap.add_apply,LinearMap.sub_apply,
    Pi.sub_apply,Pi.add_apply,turn,skip,LinearMap.coe_mk,AddHom.coe_mk,
    show -(b+c+ -(a+b+c))=a by ring,show -(c+ -(a+b+c)+a)=b by ring,
    show -(-(a+b+c)+a+b)=c by ring]

theorem nested_boundary {i j k : ℕ} (h : i=0 ∨ j=0 ∨ k=0) : nested (plain i j k) = 0 := by
  rcases h with rfl|rfl|rfl
  · funext x y z
    rw [nested,comp_apply,orbitDiff_apply]
    simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,plain,pow_zero,one_mul,Pi.zero_apply]
    ring
  · have h0 : altSides (plain i 0 k) = 0 := by
      funext x y z
      simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,plain,pow_zero,one_mul,Pi.zero_apply]
      ring
    rw [nested,comp_apply,h0,map_zero]
  · have h0 : altSides (plain i j 0) = 0 := by
      funext x y z
      simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,plain,pow_zero,mul_one,Pi.zero_apply]
      ring
    rw [nested,comp_apply,h0,map_zero]

theorem altSides_plain (i j k : ℕ) (a b c : ℂ) :
    altSides (plain (2*(i+1)) (2*(j+1)) (2*(k+1))) a b c =
      -(powE i a * iharaTwo j k b (b+c)) := by
  change altSides (fun x y z => powE i x * (powE j y * powE k z)) a b c = _
  simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,iharaTwo,two,
    show b-(b+c) = -c by ring,powE_neg]
  ring

theorem ihara_cycle (j k : ℕ) (x y : ℂ) :
    iharaTwo j k x y = iharaTwo j k y (y-x) := by
  unfold iharaTwo two
  simp only [sub_sub_cancel,powE_swap j x y,powE_swap k x y]
  ring

theorem ihara_turn (j k : ℕ) (x y : ℂ) :
    iharaTwo j k x y = iharaTwo j k (x-y) x := by
  unfold iharaTwo two
  simp only [show x-y-x= -y by ring,powE_neg]
  ring

theorem ihara_neg (j k : ℕ) (x y : ℂ) :
    iharaTwo j k (-x) (-y) = iharaTwo j k x y := by
  unfold iharaTwo
  rw [two_neg,two_neg]

theorem ihara_swap (j k : ℕ) (x y : ℂ) :
    iharaTwo j k (y-x) y = -iharaTwo j k x y := by
  unfold iharaTwo two
  simp only [show y-x-y= -x by ring,powE_swap j x y,powE_swap k x y,powE_neg]
  ring

set_option maxHeartbeats 900000 in
theorem nested_plain (i j k : ℕ) :
    nested (plain (2*(i+1)) (2*(j+1)) (2*(k+1))) = toSides (iharaThree i j k) := by
  funext a b c
  have e : iharaTwo j k c (c+ -(a+b+c)) = iharaTwo j k (a+b) (a+b+c) := by
    rw [ihara_cycle,show c+ -(a+b+c)-c= -(a+b+c) by ring,
      show c+ -(a+b+c)= -(a+b) by ring,ihara_neg]
  have f : iharaTwo j k (-(a+b+c)) (-(a+b+c)+a) = iharaTwo j k a (a+b+c) := by
    rw [ihara_turn,show -(a+b+c)-(-(a+b+c)+a) = -a by ring,ihara_neg]
  have g : iharaTwo j k (-c) (-(b+c)) = -iharaTwo j k b (b+c) := by
    rw [ihara_neg]
    simpa only [add_sub_cancel_left] using ihara_swap j k b (b+c)
  change nested _ a b c = sharp (iharaThree i j k) a b c
  rw [nested,comp_apply,orbitDiff_apply]
  simp only [altSides_plain,e,f,sharp,iharaThree,insertOne,insertTwo,
    show a-(a+b)= -b by ring,show a+b-(a+b+c)= -c by ring,
    show a+b+c-a=b+c by ring,show a-(a+b+c)= -(b+c) by ring,
    add_sub_cancel_left,powE_neg,g]
  ring

end
end BrownThree
