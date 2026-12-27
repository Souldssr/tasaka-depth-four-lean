import FourThreeAltPeaks
import FourAltFaces

/-! # The profile on the largest first slice of the alternating test -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree Moments LinearMap
variable {f g : Slice} {n s a b m x i j : ℕ} {q : Rows n}
namespace Recovery
variable {A B C D r t l : ℕ}

theorem noAlt_at (u : alt n q = 0) (x : ℕ) : Triple.NoAlt (values q x) := by
  intro a b c
  linear_combination alt_eq u x a b c

structure LocalPeaks (q : Rows n) (A r t l : ℕ) : Prop where
  top : ∀ i j k, values q A i j k ≠ 0 → i≤r ∧ j≤t ∧ k≤l
  left : ∃ i j, values q A r i j ≠ 0
  middle : ∃ i j, values q A i t j ≠ 0
  right : ∃ i j, values q A i j l ≠ 0

theorem local_peaks (p : Peaks q A B C D) : ∃ r t l, LocalPeaks q A r t l := by
  classical
  let S := univ.filter fun v : Quad n => v.a=A ∧ q v ≠ 0
  have u : S.Nonempty := by
    obtain ⟨v,h,e⟩ := p.first
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,e,h⟩⟩
  have live (v : Quad n) (e : v ∈ S) : values q A v.b v.c v.d ≠ 0 := by
    obtain ⟨_,r,w⟩ := mem_filter.mp e
    rwa [← r,values_at]
  obtain ⟨a,ha,ma⟩ := exists_max_image S Quad.b u
  obtain ⟨b,hb,mb⟩ := exists_max_image S Quad.c u
  obtain ⟨c,hc,mc⟩ := exists_max_image S Quad.d u
  refine ⟨a.b,b.c,c.d,?_,⟨_,_,live a ha⟩,⟨_,_,live b hb⟩,⟨_,_,live c hc⟩⟩
  intro i j k ne
  have wt : A+i+j+k=n := by_contra fun h => ne (off_weight _ _ _ _ _ h)
  let v : Quad n := ⟨A,i,j,k,wt⟩
  have e : v ∈ S := mem_filter.mpr ⟨mem_univ _,rfl,fun z => ne ((values_at q v).trans z)⟩
  exact ⟨ma _ e,mb _ e,mc _ e⟩

theorem full_at_first (p : Peaks q A B C D) (hz : Vanishes (Z n) q) (v : B≤A) :
    Triple.Full (values q A) := by
  intro a b c
  have e := move_all (equation_of_column hz) (unbounded_box q) a A c b
  have z (i j : ℕ) (h : A < i ∨ A < j) : values q i j c b = 0 := by
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  rw [jump_vanish (g:=fun i j => values q i j c b) (fun i j h =>
    (z i j (Or.inl h)).trans (z j i (Or.inr h)).symm),add_zero] at e
  exact e

theorem LocalPeaks.near (a : LocalPeaks q A r t l) (p : Peaks q A B C D)
    (hz : Vanishes (Z n) q) (u : alt n q = 0) (v : B≤A) :
    r<l ∧ t≤r+1 ∧ t≤l ∧ l≤t+1 ∧
    r≤B ∧ t≤C ∧ l≤D ∧ n≤A+r+t+l ∧
    (∀ i j, values q A l i j = 0) ∧
    (∀ i j, two (fun x y => values q A x l y) i j = 0) := by
  have e := full_at_first p hz v
  have h := noAlt_at u A
  have z (i j k : ℕ) (w : r < i ∨ t < j ∨ l < k) : values q A i j k = 0 := by
    by_contra ne
    have := a.top _ _ _ ne
    omega
  obtain ⟨a₀,a₁,a₂,a₃⟩ := h.limits (A:=r) (B:=t) (C:=l) e
    (fun _ _ _ h => z _ _ _ (by omega)) (fun _ _ _ h => z _ _ _ (by omega))
    (fun _ _ _ h => z _ _ _ (by omega)) a.left a.middle a.right
  obtain ⟨i,j,b⟩ := a.left
  obtain ⟨x,y,c⟩ := a.middle
  obtain ⟨d,k,g⟩ := a.right
  refine ⟨a₀,a₁,a₂,a₃,(p.val _ _ _ _ b).2.1,(p.val _ _ _ _ c).2.2.1,
    (p.val _ _ _ _ g).2.2.2,?_,h.first_empty e ?_ ?_,h.middle_two e ?_ ?_⟩
  · have wt : A+r+i+j=n := by_contra fun e => b (off_weight _ _ _ _ _ e)
    have := a.top _ _ _ b
    omega
  all_goals exact fun _ _ _ h => z _ _ _ (by omega)

end Recovery
#print axioms TasakaFour.Column.Recovery.LocalPeaks.near
end
end TasakaFour.Column
