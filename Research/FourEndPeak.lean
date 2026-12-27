import FourLetterBlocks

/-! # Joint bounds on the largest last entry and the largest final pair sum -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {h : ℕ}

structure EndPeak (F : Tensor) (h : ℕ) : Prop where
  stop : ∀ x i j k, h < k → F x i j k = 0
  live : ∃ x i j, F x i j h ≠ 0

theorem end_peak (wt : ∀ i j k d, F i j k d ≠ 0 → i+j+k+d=n)
    (v : ¬∀ i j k d, F i j k d = 0) :
    ∃ h, EndPeak F h := by
  classical
  push Not at v
  obtain ⟨x,i,j,d,z⟩ := v
  let L := (Finset.range (n+1)).filter (fun k => ∃ a b c, F a b c k ≠ 0)
  have mem (a b c k : ℕ) (u : F a b c k ≠ 0) : k ∈ L :=
    mem_filter.mpr ⟨mem_range.mpr (by have := wt a b c k u; omega),a,b,c,u⟩
  have l : L.Nonempty := ⟨d,mem x i j d z⟩
  refine ⟨L.max' l,?_,(mem_filter.mp (max'_mem L l)).2⟩
  intro a b c k hk
  by_contra u
  exact hk.not_ge (le_max' L k (mem a b c k u))

theorem Small.last_data (g : Small n h G) (v : EndPeak (delta G) h) :
    ∃ i ≤ h, ∃ j ≤ h, Small.entry n G i j h ≠ 0 := by
  have f (x i j : ℕ) (e : G x i j h ≠ 0) :
      ∃ i ≤ h, ∃ j ≤ h, Small.entry n G i j h ≠ 0 := by
    obtain ⟨w,t,u,_⟩ := g.external _ _ _ _ e
    refine ⟨i,t,j,u,?_⟩
    rwa [Small.entry,show n-i-j-h=x by omega]
  obtain ⟨x,i,j,t⟩ := v.live
  by_cases a : G x i j h = 0
  · exact f i x j (fun b => t (by rw [delta,a,b,sub_zero]))
  exact f x i j a

theorem EndPeak.sum_bound (v : EndPeak F h) (p : TailBound F t)
    (wt : ∀ i j k d, F i j k d ≠ 0 → i+j+k+d=n)
    (sym : ∀ x y a b, F x y a b = F x y b a)
    (jac : ∀ b, Jacobi (fun x y z => F x y z b))
    (eqn : ClosedEq F) : n ≤ 3*h+2*t+1 := by
  obtain ⟨x,i,j,z⟩ := v.live
  have d : j+h ≤ t := le_of_not_gt fun a => z (p _ _ _ _ a)
  by_contra bad
  obtain ⟨G,g,rfl⟩ := small_potential (show 4*h < n by omega) wt sym jac eqn v.stop
  obtain ⟨a,u,b,y,w⟩ := g.last_data v
  apply w
  refine g.subblock (k:=h) (l:=min h (t-h)) le_rfl (by omega) (by omega) ?_ a u b y
  intro i _ j hj top
  by_contra ne
  exact g.lone (by omega) i j h (n-i-j-h) ne (p _ _ _ _ (by omega))

theorem EndPeak.grid_bound (v : EndPeak F h) (s : System n F) (hn : 48 ≤ n) :
    7*n ≤ 44*h+11 := by
  by_contra bad
  obtain ⟨G,g,rfl⟩ := small_potential (show 4*h < n by omega) s.wt s.sym s.jac s.eqn v.stop
  obtain ⟨a,u,b,y,w⟩ := g.last_data v
  have hh : n ≤ 7*h := le_of_not_gt fun e => w (g.vanish e _ _ _ _)
  apply w
  refine g.separated (k:=h) (p:=7*h+2-n) (l:=h/2+1) le_rfl
    (by omega) (by omega) (by omega) (by omega) ?_ a u b y
  intro i hi j hj top
  by_contra ne
  apply g.lone (by omega) i j h (n-i-j-h) ne
  refine s.test _ _ _ _ ?_ hj ?_
  · rw [period_formula]
    omega
  unfold width
  split <;> omega

theorem System.grid_high (p : System n F) (hn : 48 ≤ n) (live : ¬∀ i j k d, F i j k d = 0) :
    ∃ i j k d, 7*n ≤ 44*d+11 ∧ F i j k d ≠ 0 := by
  obtain ⟨h,v⟩ := end_peak p.wt live
  obtain ⟨i,j,k,z⟩ := v.live
  exact ⟨i,j,k,h,v.grid_bound p hn,z⟩

#print axioms TasakaFour.Column.Curvature.EndPeak.sum_bound
#print axioms TasakaFour.Column.Curvature.EndPeak.grid_bound
#print axioms TasakaFour.Column.Curvature.System.grid_high
end
end TasakaFour.Column.Curvature
