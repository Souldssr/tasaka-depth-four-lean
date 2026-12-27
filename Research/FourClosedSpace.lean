import FourWordCanonical

/-! # A finite-dimensional space for exactly the normalized solutions -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
open LinearMap

def pureSpace (n : ℕ) : Submodule ℚ (Rows n) where
  carrier := {q | Vanishes (Z n) q ∧ project n q = 0 ∧ PairZero (values q)}
  zero_mem' := by
    exact ⟨vanishes_iff.mpr (map_zero _),map_zero _,by
      simp [PairZero,bracket,frontComm,backComm,values]⟩
  add_mem' := by
    rintro x y ⟨hx,px,ax⟩ ⟨hy,py,ay⟩
    refine ⟨vanishes_iff.mpr (by rw [map_add,vanishes_iff.mp hx,vanishes_iff.mp hy,add_zero]),
      by rw [map_add,px,py,add_zero],?_⟩
    intro a b c d
    simp only [bracket,frontComm,backComm,values_add]
    have u := ax a b c d
    have v := ay a b c d
    unfold bracket frontComm backComm at u v
    linear_combination u+v
  smul_mem' := by
    rintro c x ⟨hx,px,ax⟩
    refine ⟨vanishes_iff.mpr (by rw [map_smul,vanishes_iff.mp hx,smul_zero]),
      by rw [map_smul,px,smul_zero],?_⟩
    intro a b k d
    simp only [bracket,frontComm,backComm,values_smul]
    have u := ax a b k d
    unfold bracket frontComm backComm at u
    linear_combination c*u

theorem mem_pure : q ∈ pureSpace n ↔
    Vanishes (Z n) q ∧ project n q = 0 ∧ PairZero (values q) := Iff.rfl

def closedMap (n : ℕ) : pureSpace n →ₗ[ℚ] Rows n :=
  (allBrackets n).domRestrict (pureSpace n)

def closedSpace (n : ℕ) := range (closedMap n)

theorem closed_inj (n : ℕ) : Function.Injective (closedMap n) := by
  intro u v e
  apply sub_eq_zero.mp
  have hx : closedMap n (u-v) = 0 := by rw [map_sub,e,sub_self]
  obtain ⟨a,b,_⟩ := mem_pure.mp (u-v).property
  exact Subtype.ext (project_zero a b ((allBrackets_zero _).mp hx))

theorem closed_dim (n : ℕ) : finrank ℚ (closedSpace n) = finrank ℚ (pureSpace n) :=
  finrank_range_of_inj (closed_inj n)

theorem closed_mem (w : ∀ i j k d, F i j k d ≠ 0 → i+j+k+d=n)
    (j : ∀ d, Jacobi (fun i j k => F i j k d))
    (h : ∀ i j k d, F i j k d = F i j d k) :
    restrictWeight n F ∈ closedSpace n ↔ ClosedEq F := by
  rw [closed_realized w j h]
  constructor
  · rintro ⟨u,e⟩
    refine ⟨u.val,(mem_pure.mp u.property).1,?_⟩
    have t : allBrackets n u.val = restrictWeight n F := e
    funext a b c d
    rw [← allBrackets_values,t,restrict_eq w]
  intro t
  obtain ⟨q,hq,pq,e⟩ := ((closed_unique w j h).mp ((closed_realized w j h).mpr t)).exists
  have s : PairZero (values q) := by
    unfold PairZero
    rw [e]
    exact h
  refine ⟨⟨q,mem_pure.mpr ⟨hq,pq,s⟩⟩,?_⟩
  funext u
  change bracket (values q) u.a u.b u.c u.d = _
  rw [e]
  rfl

#print axioms TasakaFour.Column.Curvature.closed_inj
#print axioms TasakaFour.Column.Curvature.closed_dim
#print axioms TasakaFour.Column.Curvature.closed_mem
end
end TasakaFour.Column.Curvature
