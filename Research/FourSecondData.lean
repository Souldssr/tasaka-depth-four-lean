import FourJointNear

/-! # Reading the strict head information from the second position -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

def depthThreeSpace : Submodule ℚ Triple.Form where
  carrier := {P | Triple.Full P}
  zero_mem' := by
    intro a b c
    simp [jump]
  add_mem' := by
    intro P W h g a b c
    have x := h a b c
    have y := g a b c
    simp only [jump,Pi.add_apply,add_sub_add_comm,mul_add,sum_add_distrib] at x y ⊢
    linear_combination x+y
  smul_mem' := by
    intro t P h a b c
    have x := h a b c
    simp only [Pi.smul_apply,smul_eq_mul,jump,← mul_sub,mul_left_comm _ t,← mul_sum] at x ⊢
    linear_combination t*x

def threeSkew : depthThreeSpace →ₗ[ℚ] Triple.Form where
  toFun P i j k := P.val i j k - P.val i k j
  map_add' P W := by
    funext i j k
    simp only [Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' a P := by
    funext i j k
    simp only [Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem threeSkew_inj : ker threeSkew = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro P h
  have f : Triple.Full P.val := P.property
  apply Subtype.ext
  funext i j k
  exact f.last (fun x y z => sub_eq_zero.mp (congrFun (congrFun (congrFun h x) y) z)) i j k

def secondSkew (n m : ℕ) : Rows n →ₗ[ℚ] Triple.Form where
  toFun q i j k := values q i m j k - values q i m k j
  map_add' q w := by
    funext i j k
    simp only [Pi.add_apply,values_add]
    ring
  map_smul' a q := by
    funext i j k
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,values_smul]
    ring

def onTriple (s m : ℕ) : Triple.Form →ₗ[ℚ] HeadData s m where
  toFun P d u :=
    let i := headStart s m d.val + u.val
    let j := s-d.val-1-i
    P i j (d.val+1) - P j i (d.val+1)
  map_add' P W := by
    funext d u
    simp only [Pi.add_apply]
    ring
  map_smul' a P := by
    funext d u
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def readSecond (n m : ℕ) : Rows n →ₗ[ℚ] HeadData (n-m) m :=
  (onTriple (n-m) m).comp (depthThreeSpace.subtype.comp
    (threeSkew.leftInverse.comp (secondSkew n m)))

theorem Head.second (p : Head (values q) m) : readSecond n m q = readHead n m q := by
  let T : depthThreeSpace := ⟨values q m,p.full⟩
  have w : secondSkew n m q = threeSkew T := by
    funext i j k
    change values q i m j k - values q i m k j = values q m i j k - values q m i k j
    have h := p.symmetric i j k
    unfold cutFirst at h
    linear_combination -h
  rw [readSecond,comp_apply,comp_apply,comp_apply,w,leftInverse_apply_of_inj threeSkew_inj]
  rfl

theorem above_second (p : Peaks q A B C D) (b : B<m) : readSecond n m q = 0 := by
  have z (i j k : ℕ) : values q i m j k = 0 := by
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  have v : secondSkew n m q = 0 := by
    funext i j k
    simp [secondSkew,z]
  simp only [readSecond,comp_apply,v,map_zero]

#print axioms TasakaFour.Column.Curvature.Head.second
#print axioms TasakaFour.Column.Curvature.above_second
end
end TasakaFour.Column.Curvature
