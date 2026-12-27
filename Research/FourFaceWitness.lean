import FourFaceSystem

/-!
# A witness at the maximum in the last slot

The actual last interval gives s ≥ 16 for the two-variable system.
This excludes the exceptional small system at s = 3.
-/
namespace TasakaFour.Column
noncomputable section
open FaceConditions
variable {n A B C D l : ℕ} {f : Tensor} {q : Rows n}

theorem FaceConditions.growth (p : FaceConditions n A f) (h : Low f A l)
    (ne : ∃ i j k, f A i j k ≠ 0) : A+1+5*l+2 ≤ n := by
  have lo (a b c : ℕ) (v : f A a b c ≠ 0) : l < a := by
    cases a with
    | zero => have := p.positive_slots _ _ _ v; omega
    | succ a =>
      by_contra! lt
      have w := h a b c (by omega)
      unfold part at w
      rw [p.front,w,mul_zero] at v
      exact v rfl
  obtain ⟨i,j,k,v,hk,hj,_⟩ := p.spread ne
  have := (p.box _ _ _ _ v).1
  rw [p.symmetric,p.fst,p.symmetric] at v
  have := lo _ _ _ v
  omega

structure ThreeFaces (f : Tensor) (A D : ℕ) : Prop where
  a : ∀ i j k, f A i j k = f A i k j
  b : ∀ i j k, f i D j k = f i D k j
  d : ∀ i j k, f i j k D = f i j D k

theorem LastLayer.conditions (p : LastLayer q A B C D) (h : ThreeFaces (values q) A D) :
    FaceConditions n A (values q) := by
  obtain ⟨hc,hb,ha⟩ := p.side h.d
  rw [← ha] at h
  refine ⟨equation_of_column p.vanish,?_,fun a b c d e => (p.val a b c d e).1,h.a,h.b,h.d⟩
  apply boxed
  intro u hu
  have := p.top u hu
  omega

theorem LastLayer.witness (p : LastLayer q A B C D) (hn : 48 ≤ n)
    (h : ThreeFaces (values q) A D) :
    3*n+4 ≤ 8*D ∧ ∃ l s, D+l+s=n ∧ 4*l+2 ≤ s ∧ 16 ≤ s ∧
      System s (rest (values q) A l) (part (values q) A l) ∧
      ∃ i j, part (values q) A l i j ≠ 0 := by
  classical
  obtain ⟨_,hb,ha⟩ := p.side h.d
  have z := p.conditions h
  have ne : ∃ i j k, values q A i j k ≠ 0 := by
    obtain ⟨v,hv,e⟩ := p.first
    exact ⟨v.b,v.c,v.d,by rw [← e,values_at]; exact hv⟩
  have key : ∃ a, ∃ i j, part (values q) A a i j ≠ 0 := by
    obtain ⟨v,hv,e⟩ := p.second
    exact ⟨v.a,v.c,v.d,by rw [part,ha,← hb,← e,values_at]; exact hv⟩
  let l := Nat.find key
  have lo : Low (values q) A l := by
    intro i j k lt
    by_contra hu
    exact Nat.find_min key lt ⟨j,k,hu⟩
  have := z.growth lo ne
  have := z.bound ne
  have := p.above
  exact ⟨by omega,l,n-(D+l),by omega,by omega,by omega,z.of_low lo _ (by omega),
    Nat.find_spec key⟩

/-- The universal binary statement would force a nontrivial transposition
on at least one of the three maximal slices. -/
def Rigid (s : ℕ) := ∀ w u, System s w u → ∀ i j, u i j = 0

theorem LastLayer.obstruction (p : LastLayer q A B C D) (hn : 48 ≤ n)
    (zero : ∀ s, 16 ≤ s → s+D ≤ n → Rigid s) : ¬ ThreeFaces (values q) A D := by
  intro h
  obtain ⟨_,l,s,hs,_,hi,sys,i,j,ne⟩ := p.witness hn h
  exact ne (zero s hi (by omega) _ _ sys i j)

#print axioms TasakaFour.Column.FaceConditions.growth
#print axioms TasakaFour.Column.LastLayer.witness
#print axioms TasakaFour.Column.LastLayer.obstruction
end
end TasakaFour.Column
