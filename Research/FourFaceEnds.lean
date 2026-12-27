import FourTopEndpoint

/-!
# The first slice is active and meets the last slice

The extreme coefficient of the largest panel, transported by the
adjacent-binomial symmetry, is the first nonzero entry of U₀. The
gap estimate can therefore use the actual maximum rather than an
intermediate index of a minimizing triple.
-/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset
variable {n A m l r : ℕ} {q : Tensor}


variable (p : FaceConditions n A q)
include p

theorem high_exists (ne : ∃ i j k, part q A i j k ≠ 0) :
    ∃ m, High q A m ∧ ∃ i j, part q A m i j ≠ 0 := by
  classical
  let s := (range (A+1)).filter (fun a => ∃ i j, part q A a i j ≠ 0)
  have mem (a i j : ℕ) (v : part q A a i j ≠ 0) : a ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (p.first _ _ _ _ v)),i,j,v⟩
  obtain ⟨a,i,j,va⟩ := ne
  have e : s.Nonempty := ⟨a,mem _ _ _ va⟩
  refine ⟨s.max' e,?_,(mem_filter.mp (s.max'_mem e)).2⟩
  intro b u v lt
  by_contra t
  exact lt.not_ge (s.le_max' b (mem _ _ _ t))

theorem end_active (h : High q A m) (ne : ∃ i j, part q A m i j ≠ 0)
    (hm : 1 ≤ m) (e : A+1+m+(l+2)=n) : part q A 0 (l+1) (m+1) ≠ 0 := by
  have a := (p.top_system h hm (l+2) e).endpoint (p.active_panel ne)
  rw [p.panel_endpoint,p.part_shift l 0] at a
  intro z
  exact a (by rw [z,zero_div,mul_zero,zero_div])

theorem initial_part (h : High q A m) (e : A+1+m+(l+2)=n)
    (i j : ℕ) (v : part q A 0 i j ≠ 0) : l+1 ≤ i := by
  have := (p.box _ _ _ _ v).1
  have : j ≤ m+1 := le_of_not_gt fun t => v (p.high_third h _ _ _ t)
  omega

theorem end_gap (h : High q A m) (e : A+1+m+(l+2)=n)
    (v : part q A 0 (l+1) (m+1) ≠ 0) : 3*l ≤ m ∧ m < A := by
  have w : q A (l+1) (m+1) 1 ≠ 0 := by
    rw [p.fst,p.symmetric,p.front]
    exact mul_ne_zero (adjacent_ne _) v
  refine ⟨p.gap w ?_,by have := p.top_limit _ _ _ w; omega⟩
  intro i j z
  rw [p.fst,p.symmetric,p.front] at z
  exact p.initial_part h e i j (right_ne_zero_of_mul z)

structure Ends (n A m l : ℕ) (q : Tensor) : Prop where
  sum : A+1+m+(l+2)=n
  gap : 3*l ≤ m
  cap : m < A
  high : High q A m
  live : part q A 0 (l+1) (m+1) ≠ 0
  low : System (m+l+2) (rest q A 0) (part q A 0)
  top : TopSystem (l+2) (rest q A m) (panel q A m)
  first : ∀ i j, part q A 0 i j ≠ 0 → l+1 ≤ i

theorem ends (ne : ∃ i j k, part q A i j k ≠ 0) (hn : A+3 < n) :
    ∃ m l, Ends n A m l q := by
  obtain ⟨m,h,a⟩ := p.high_exists ne
  obtain ⟨i,j,v⟩ := a
  have := (p.box _ _ _ _ v).1
  have := p.part_pos _ _ _ v
  have : i ≤ m+1 := le_of_not_gt fun t => v (p.high_second h _ _ _ t)
  have : j ≤ m+1 := le_of_not_gt fun t => v (p.high_third h _ _ _ t)
  have hm : 1 ≤ m := by omega
  let l := i+j-2
  have e : A+1+m+(l+2)=n := by unfold l; omega
  have z := p.end_active h ⟨i,j,v⟩ hm e
  obtain ⟨a,b⟩ := p.end_gap h e z
  exact ⟨m,l,e,a,b,h,z,p.of_low (by intro a _ _ ha; omega) _ (by omega),
    p.top_system h hm _ e,p.initial_part h e⟩

#print axioms TasakaFour.Column.FaceConditions.ends

end
end TasakaFour.Column.FaceConditions
