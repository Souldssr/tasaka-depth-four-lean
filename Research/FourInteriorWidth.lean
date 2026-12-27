import FourCurvePeak

/-! # A two-sided restriction on every nonzero interior slice -/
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
namespace Hollow
variable (p : Hollow s P)
include p

theorem crosses (z : ∀ i j k, i<m → P i j k = 0)
    (i j k : ℕ) (ne : P i j k ≠ 0) :
    ∃ a b, a+b=i+j ∧ 2*m≤a ∧ a < b ∧ P a b k ≠ 0 := by
  cases m with
  | zero =>
    rcases lt_trichotomy i j with u|rfl|u
    · exact ⟨i,j,rfl,Nat.zero_le _,u,ne⟩
    · exact (ne (neg_eq_self.mp (p.swap _ _ _).symm)).elim
    exact ⟨j,i,Nat.add_comm _ _,Nat.zero_le _,u,fun h => ne (by rw [p.swap,h,neg_zero])⟩
  | succ m =>
    cases k with
    | zero => exact (ne (p.axes _ _ _ (Or.inr (Or.inr rfl)))).elim
    | succ k =>
      by_contra! bad
      have sk (a b : ℕ) : level P (k+1) a b = -level P (k+1) b a := p.swap a b _
      have bnd : Band (halves (level P (k+1))) (i+j) (m+1) m := by
        intro x y t h v
        have nz : P x y (k+1) ≠ 0 := fun e => v (sub_eq_zero.mp
          ((halves_eq sk x y).trans e))
        have u : m+1≤x := le_of_not_gt fun g => nz (z x y _ g)
        have l : x < 2*(m+1) := lt_of_not_ge fun g => nz (bad x y t g h)
        omega
      have e := bnd.initial ?_ i j rfl
      · exact ne ((halves_eq sk i j).symm.trans (sub_eq_zero.mpr e))
      intro x hx
      have w := p.width z _ _ _ ne
      have t := jump_flip (i+j-x) x (halves (level P (k+1)))
      rw [halves_jump sk,p.low_moments z _ _ _ (by omega),show i+j-x+x=i+j by omega] at t
      have b : level P (k+1) x (i+j-x) = 0 := z _ _ _ (by omega)
      have a : level P (k+1) (i+j-x) x = 0 := by rw [sk,b,neg_zero]
      simpa only [halves,a,b,zero_div,zero_add,neg_zero] using t

theorem sixfold (z : ∀ i j k, i<m → P i j k = 0)
    (i j k : ℕ) (ne : P i j k ≠ 0) :
    ∃ x y h, 2*m≤h ∧ h+4*m < s ∧ P x y h ≠ 0 := by
  obtain ⟨a,b,_,ha,hb,v⟩ := p.crosses z i j k ne
  have e := p.cycle a b k
  by_cases r : P b k a = 0
  · have t : P k a b ≠ 0 := by intro w; rw [r,w,add_zero,add_zero] at e; exact v e
    have := p.width z _ _ _ t
    have := p.wt _ _ _ t
    exact ⟨k,a,b,by omega,by omega,t⟩
  have := p.width z _ _ _ r
  have := p.wt _ _ _ r
  exact ⟨b,k,a,ha,by omega,r⟩

theorem seven (i j k : ℕ) (ne : P i j k ≠ 0) : 7≤s := by
  obtain ⟨_,_,_,_,_,_⟩ := p.sixfold (m:=1) (fun _ _ _ _ => p.axes _ _ _ (by omega)) i j k ne
  omega

end Hollow

theorem Node.sharp (p : Node P) (wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s)
    (v : ∃ i j k, P i j k ≠ 0) :
    (s=3 ∧ P 0 3 0 ≠ 0) ∨
    (7≤s ∧ Hollow s (interior P) ∧ ∃ i j k, interior P i j k ≠ 0) := by
  rcases p.axis_or_interior wt v with a | ⟨_,e,x,y,k,t⟩
  · exact Or.inl a
  exact Or.inr ⟨e.seven x y k t,e,x,y,k,t⟩

#print axioms TasakaFour.Column.Curvature.Hollow.crosses
#print axioms TasakaFour.Column.Curvature.Hollow.sixfold
#print axioms TasakaFour.Column.Curvature.Node.sharp
end
end TasakaFour.Column.Curvature
