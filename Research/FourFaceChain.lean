import FourFaceWitness

/-!
# Two successive gaps at the first active triple

First minimize one of the three symmetric indices, then a second.
The gap inequality applies to each consecutive pair of these indices.
-/
namespace TasakaFour.Column
noncomputable section
open FaceConditions
variable {n A B C D l : ℕ} {q : Tensor}

namespace FaceConditions
variable (p : FaceConditions n A q)
include p

theorem chain (ne : ∃ i j k, q A i j k ≠ 0) :
    ∃ a b c, q A (a+1) (b+1) (c+1) ≠ 0 ∧ 3*a ≤ b ∧ 3*b ≤ c ∧ c < A := by
  classical
  let a := Nat.find ne
  have va : ∃ j k, q A a j k ≠ 0 := Nat.find_spec ne
  let b := Nat.find va
  obtain ⟨c,vc⟩ := Nat.find_spec va
  have v : q A a b c ≠ 0 := vc
  have := p.positive_slots _ _ _ v
  have := p.top_limit _ _ _ v
  have pa : a-1+1=a := by omega
  have pb : b-1+1=b := by omega
  have pc : c-1+1=c := by omega
  have g : 3*(a-1) ≤ b-1 := p.gap (k:=c) (by rw [pa,pb]; exact v) (by
    intro i j e
    rw [pa]
    exact Nat.find_min' ne ⟨j,c,e⟩)
  have t : 3*(b-1) ≤ c-1 := p.gap (k:=a) (by
    rw [pb,pc,p.fst,p.symmetric]
    exact v) (by
    intro i j e
    rw [pb]
    rw [p.fst,p.symmetric] at e
    exact Nat.find_min' va ⟨j,e⟩)
  exact ⟨a-1,b-1,c-1,by rw [pa,pb,pc]; exact v,g,t,by omega⟩

theorem sharp (ne : ∃ i j k, q A i j k ≠ 0) : 9*n+8 ≤ 22*(A+1) := by
  obtain ⟨a,b,c,h,ha,hb,hc⟩ := p.chain ne
  have := (p.box _ _ _ _ h).1
  omega

theorem leading_gap (h : Low q A l) (i j : ℕ) (ne : part q A l i j ≠ 0) : 3*l < i := by
  have v : q A (l+1) i j ≠ 0 := by
    rw [p.front]
    exact mul_ne_zero (adjacent_ne _) ne
  have := p.positive_slots _ _ _ v
  have r : 3*l ≤ i-1 := p.gap (k:=j) (by rw [show i-1+1=i by omega]; exact v) (by
    intro a b hv
    cases a with
    | zero => have := p.positive_slots _ _ _ hv; omega
    | succ a =>
      by_contra! lt
      have z := h a b j (by omega)
      unfold part at z
      rw [p.front,z,mul_zero] at hv
      exact hv rfl)
  omega

theorem sharp_growth (h : Low q A l) (ne : ∃ i j k, q A i j k ≠ 0) :
    A+1+13*l+2 ≤ n := by
  obtain ⟨a,b,c,v,ha,hb,hc⟩ := p.chain ne
  have := (p.box _ _ _ _ v).1
  have ll : l ≤ a := by
    by_contra! lt
    have z := h a (b+1) (c+1) lt
    unfold part at z
    rw [p.front,z,mul_zero] at v
    exact v rfl
  omega

end FaceConditions

theorem LastLayer.sharp {w : Rows n} (p : LastLayer w A B C D) (hn : 48 ≤ n)
    (h : ThreeFaces (values w) A D) :
    9*n+8 ≤ 22*D ∧ ∃ l s, D+l+s=n ∧ 12*l+2 ≤ s ∧ 18 ≤ s ∧
      System s (rest (values w) A l) (part (values w) A l) ∧
      (∀ i j, part (values w) A l i j ≠ 0 → 3*l < i) ∧
      ∃ i j, part (values w) A l i j ≠ 0 := by
  classical
  obtain ⟨_,hb,ha⟩ := p.side h.d
  have z := p.conditions h
  have ne : ∃ i j k, values w A i j k ≠ 0 := by
    obtain ⟨v,hv,e⟩ := p.first
    exact ⟨v.b,v.c,v.d,by rw [← e,values_at]; exact hv⟩
  have key : ∃ a, ∃ i j, part (values w) A a i j ≠ 0 := by
    obtain ⟨v,hv,e⟩ := p.second
    exact ⟨v.a,v.c,v.d,by rw [part,ha,← hb,← e,values_at]; exact hv⟩
  let l := Nat.find key
  have lo : Low (values w) A l := by
    intro i j k lt
    by_contra hu
    exact Nat.find_min key lt ⟨j,k,hu⟩
  have := z.sharp_growth lo ne
  have := z.sharp ne
  have := p.above
  exact ⟨by omega,l,n-(D+l),by omega,by omega,by omega,z.of_low lo _ (by omega),
    z.leading_gap lo,Nat.find_spec key⟩

#print axioms TasakaFour.Column.FaceConditions.chain
#print axioms TasakaFour.Column.FaceConditions.sharp
#print axioms TasakaFour.Column.FaceConditions.leading_gap
#print axioms TasakaFour.Column.LastLayer.sharp
end
end TasakaFour.Column
