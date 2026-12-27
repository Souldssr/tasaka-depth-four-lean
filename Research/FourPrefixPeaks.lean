import FourPrefixTriangle

/-! # Sharp position of the third maximum under prefix symmetry -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {A B C D : ℕ}

namespace PrefixSym
variable (h : PrefixSym (values q)) (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
include h hz p

theorem peaks : A=B ∧ C=A+1 ∧ C≤D := by
  have e := equation_of_column hz
  have b := unbounded_box q
  have u (i j k d : ℕ) (ne : values q i j k d ≠ 0) :
      i ≤ A ∧ i ≤ B ∧ j ≤ A ∧ j ≤ B ∧ k ≤ C := by
    have v := p.val _ _ _ _ ne
    rw [h] at ne
    have w := p.val _ _ _ _ ne
    omega
  have eq : A=B := by
    obtain ⟨v,t,a⟩ := p.first
    obtain ⟨w,y,c⟩ := p.second
    have := u v.a v.b v.c v.d (by rwa [values_at])
    have := u w.a w.b w.c w.d (by rwa [values_at])
    omega
  refine ⟨eq,?_,(p.caps hz).2⟩
  by_cases g : C ≤ A
  · obtain ⟨v,t,a⟩ := p.first
    have z := h.top e b (m:=A) (fun i j k d ne => by have := u i j k d ne; omega) v.b v.c v.d
    rw [← a,values_at] at z
    exact (t z).elim
  obtain ⟨v,t,a⟩ := p.third
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C ≠ 0)
  have cp := h.cap v.d (m:=m+1) (fun i j k d ne => by have := u i j k d ne; omega)
  have live : mid (values q) v.d v.b (m+1) v.a ≠ 0 := by
    have z : values q v.a (m+1) v.b v.d = 0 := by
      by_contra ne
      have := u _ _ _ _ ne
      omega
    change v.c = m+1 at a
    rwa [mid,between,z,sub_zero,← a,values_at]
  obtain ⟨i,j,l⟩ := (h.tri e b v.d).active cp ⟨v.b,v.a,live⟩
  have r : m ≤ A := by
    by_contra bad
    have z (i j : ℕ) : values q m i j v.d = 0 :=
      not_not.mp fun ne => bad (u _ _ _ _ ne).1
    exact l (by rw [level,mid,between,z,z,sub_zero])
  omega

theorem scale (d i j : ℕ) :
    bin (i+1) i * lowerSum (fun x y => lead (values q) A x y d) (j+1) i =
    bin (j+1) j * lowerSum (fun x y => lead (values q) A x y d) (i+1) j := by
  have a := (h.peaks hz p).2.1
  exact (h.tri (equation_of_column hz) (unbounded_box q) d).scale
    (h.cap d (m:=A+1) (fun i j k d ne => by have := p.val i j k d ne; omega)) i j

theorem visible (i j d : ℕ) (ne : values q i j C d ≠ 0) :
    ∃ u v, u+v+A+d=n ∧ 3*u < v ∧ v ≤ A+1 ∧ lead (values q) A u v d ≠ 0 := by
  have a := (h.peaks hz p).2.1
  have cp := h.cap d (m:=A+1) (fun i j k d ne => by have := p.val i j k d ne; omega)
  have live : mid (values q) d j (A+1) i ≠ 0 := by
    have z : values q i (A+1) j d = 0 := by
      rw [h]
      by_contra bad
      have := p.val _ _ _ _ bad
      omega
    rwa [mid,between,z,sub_zero,← a]
  obtain ⟨u,v,x,y,z,l⟩ := (h.tri (equation_of_column hz) (unbounded_box q) d).top_quarter cp
    ⟨j,i,live⟩
  have t := (unbounded_box q i j C d ne).1
  exact ⟨u,v,by omega,y,z,l⟩

theorem region : 3*n < 7*A + 3*D + 4 := by
  obtain ⟨v,t,a⟩ := p.third
  obtain ⟨i,j,b,c,d,_⟩ := h.visible hz p v.a v.b v.d (by rwa [← a,values_at])
  have := p.top _ t
  omega

end PrefixSym

#print axioms TasakaFour.Column.Curvature.PrefixSym.peaks
#print axioms TasakaFour.Column.Curvature.PrefixSym.scale
#print axioms TasakaFour.Column.Curvature.PrefixSym.visible
#print axioms TasakaFour.Column.Curvature.PrefixSym.region

end
end TasakaFour.Column.Curvature
