import FourSplitSize

/-! # A strict head peak is larger than three eighths of the total -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {C D d r a k : ℕ} {g : Slice}
variable {A B : ℕ}

theorem Split.box_size (p : Split P)
    (wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s)
    (u : capped C P) (v : ∀ i j k, D < k → P i j k = 0) (w : C ≤ D)
    (live : ∃ i j k, P i j k ≠ 0) :
    3*s ≤ 4*C+D+1 ∧ s ≤ 2*C := by
  obtain ⟨d,i,j,_,e,_,h⟩ := p.size wt u v w live
  omega

theorem strict_size (p : Peaks q A B C D) (e : Vanishes (Z n) q)
    (w : PairZero (values q)) (h : D < max A B) :
    A=B ∧ 3*n ≤ 3*A+4*C+D+1 ∧ n ≤ A+2*C ∧ 3*n+4 ≤ 8*A := by
  obtain ⟨ab,t,_⟩ := strict_head p e w h
  obtain ⟨_,z⟩ := strict_bound p e w h
  have cd := (p.caps e).2
  have hit (i j k : ℕ) (u : lead (values q) A i j k ≠ 0) :
      A+i+j+k=n ∧ i ≤ C ∧ j ≤ C ∧ k ≤ D := by
    have r (i j : ℕ) (v : values q A i j k ≠ 0) :
        A+i+j+k=n ∧ i ≤ C ∧ j ≤ C ∧ k ≤ D := by
      have := (unbounded_box q) _ _ _ _ v
      have := p.val _ _ _ _ v
      have b : i ≤ C := le_of_not_gt fun g => v (z i j k g).1
      omega
    by_cases a : values q A i j k = 0
    · have := r j i (fun b => u (by rw [lead,a,b,sub_zero]))
      omega
    exact r i j a
  have l : ∃ i j k, lead (values q) A i j k ≠ 0 := by
    by_contra! y
    obtain ⟨v,hv,u⟩ := p.first
    have b := (t.zero y v.b v.c v.d).1
    rw [← u,values_at] at b
    exact hv b
  have r := t.split.box_size (s:=n-A) (fun i j k v => by have := hit i j k v; omega)
    (fun i j k u => by by_contra g; have := hit i j k g; omega)
    (fun i j k u => by by_contra g; have := hit i j k g; omega) cd l
  omega

#print axioms TasakaFour.Column.Curvature.Split.box_size
#print axioms TasakaFour.Column.Curvature.strict_size
end
end TasakaFour.Column.Curvature
