import FourTarget
import FourCost

/-! # A bounded window for the last maximum in a potential counterexample -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n : ℕ}

/-- The four maxima are taken separately over the support of one column. -/
structure Peaks (q : Rows n) (A B C D : ℕ) : Prop where
  top : ∀ v, q v ≠ 0 → v.a ≤ A ∧ v.b ≤ B ∧ v.c ≤ C ∧ v.d ≤ D
  first : ∃ v, q v ≠ 0 ∧ v.a = A
  second : ∃ v, q v ≠ 0 ∧ v.b = B
  third : ∃ v, q v ≠ 0 ∧ v.c = C
  last : ∃ v, q v ≠ 0 ∧ v.d = D

theorem has_peaks {q : Rows n} (ne : q ≠ 0) : ∃ A B C D, Peaks q A B C D := by
  classical
  let s := univ.filter fun v => q v ≠ 0
  have e (v) : v ∈ s ↔ q v ≠ 0 := by simp [s]
  obtain ⟨w,hw⟩ := Function.ne_iff.mp ne
  have non : s.Nonempty := ⟨w,(e w).mpr hw⟩
  obtain ⟨a,ha,ma⟩ := exists_max_image s Quad.a non
  obtain ⟨b,hb,mb⟩ := exists_max_image s Quad.b non
  obtain ⟨c,hc,mc⟩ := exists_max_image s Quad.c non
  obtain ⟨d,hd,md⟩ := exists_max_image s Quad.d non
  refine ⟨a.a,b.b,c.c,d.d,?_,⟨a,(e a).mp ha,rfl⟩,⟨b,(e b).mp hb,rfl⟩,
    ⟨c,(e c).mp hc,rfl⟩,⟨d,(e d).mp hd,rfl⟩⟩
  intro v hv
  have h := (e v).mpr hv
  exact ⟨ma v h,mb v h,mc v h,md v h⟩

theorem Peaks.caps {q : Rows n} {A B C D : ℕ} (p : Peaks q A B C D)
    (hz : Vanishes (Z n) q) : B ≤ A+1 ∧ C ≤ D := by
  obtain ⟨b,hb,rfl⟩ := p.second
  obtain ⟨c,hc,rfl⟩ := p.third
  refine ⟨?_,bound_c hz D (fun u hu => (p.top u hu).2.2.2) c hc⟩
  have ha : ∀ i j k l, values q i j k l ≠ 0 → i ≤ A := by
    intro i j k l h
    unfold values at h
    split at h
    next ht => exact (p.top ⟨i,j,k,l,ht⟩ h).1
    next => exact (h rfl).elim
  by_contra! h
  exact hb ((values_at q b).symm.trans
    (second_cap (equation_of_column hz) ha b.a b.b b.c b.d b.total h))

theorem prefix_le (n : ℕ) : prefixSize n ≤ n := Nat.sub_le _ _

/-- In the restricted space the first index is strictly below the last
maximum. If it exceeds n/3, the next maximum is exactly one larger. -/
theorem Peaks.window {q : Rows n} {A B C D : ℕ} (p : Peaks q A B C D)
    (hn : 24 ≤ n) (hz : Vanishes (Z n) q)
    (pa : testFirst (prefix_le n) q) (pb : testSecond (prefix_le n) q) :
    n < 3*D ∧ A < D ∧ B ≤ D ∧ C ≤ D ∧ B ≤ A+1 ∧
    (n < 3*A → B = A+1) ∧ (n < 3*B → B ≤ C) := by
  obtain ⟨h₁,h₂⟩ := p.caps hz
  have cut : n-prefixSize n = n/3+1 := by unfold prefixSize; omega
  have ha : n < 3*A → A < B := by
    intro h
    by_contra! h'
    obtain ⟨a,hq,he⟩ := p.first
    apply hq
    apply first_excluded hz pa a (by omega)
    intro w hw
    have := p.top w hw
    omega
  have hb : n < 3*B → B ≤ C := by
    intro h
    by_contra! h'
    obtain ⟨b,hq,he⟩ := p.second
    apply hq
    apply second_excluded hz pb b (by omega)
    intro w hw
    have := p.top w hw
    omega
  have hd : n < 3*D := by
    by_contra! he
    obtain ⟨d,hq,_⟩ := p.last
    have all (w : Quad n) (hw : q w ≠ 0) :
        w.a ≤ n/3 ∧ w.b ≤ n/3 ∧ w.c ≤ n/3 ∧ w.d ≤ n/3 := by
      have := p.top w hw
      omega
    exact hq (congrFun (bounded_zero hz all (by omega)) d)
  omega

/-- All conditions on the residual last-maximum case, with no rank
or surjectivity hypotheses. -/
structure Window (q : Rows n) (A B C D : ℕ) : Prop extends Peaks q A B C D where
  vanish : Vanishes (Z n) q
  first_test : testFirst (prefix_le n) q
  second_test : testSecond (prefix_le n) q
  below : n < 3*D
  above : D + 2*n/5 ≤ n+1
  a_lt : A < D
  b_le : B ≤ D
  c_le : C ≤ D
  cap : B ≤ A+1
  front : n < 3*A → B = A+1
  middle : n < 3*B → B ≤ C

/-- Every nonzero column passing the three sets of tests lies in
the stated window. This is a support theorem, not a vanishing claim. -/
theorem window_of_tests (hn : 24 ≤ n) {q : Rows n} (hq : q ≠ 0)
    (hz : Vanishes (Z n) q) (ht : tests (prefix_le n)
      (show lastSize n ≤ n by unfold lastSize; omega) q = 0) :
    ∃ A B C D, Window q A B C D := by
  obtain ⟨pa,pb,hd⟩ := tests_zero ht
  obtain ⟨A,B,C,D,p⟩ := has_peaks hq
  obtain ⟨lo,ha,hb,hc,cap,front,mid⟩ := p.window hn hz pa pb
  obtain ⟨d,hv,e⟩ := p.last
  have hh := hd d hv
  unfold lastSize at hh
  exact ⟨A,B,C,D,p,hz,pa,pb,lo,by omega,ha,hb,hc,cap,front,mid⟩

theorem window_of_failure (hn : 24 ≤ n) (fail : ¬ TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), Window q A B C D := by
  have hr : lastSize n ≤ n := by unfold lastSize; omega
  obtain ⟨q,hq,hz,ht⟩ := exists_column (prefix_le n) hr (fits hn) fail
  obtain ⟨A,B,C,D,p⟩ := window_of_tests hn hq hz ht
  exact ⟨q,A,B,C,D,p⟩

#print axioms TasakaFour.Column.Peaks.window
#print axioms TasakaFour.Column.window_of_failure
#print axioms TasakaFour.Column.window_of_tests
end
end TasakaFour.Column
