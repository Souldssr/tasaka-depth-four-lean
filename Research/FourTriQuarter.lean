import FourTriJac

/-!
# An extreme coefficient on the penultimate Jacobi slice

If the first possible active coefficient has index l, reflection
provides l vanishing moments at the far end of the diagonal.
The Pascal minor therefore gives 4*l < r for a nonzero slice of sum r.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {r l : ℕ} {f : Slice}

theorem quarter_detect (hf : ∀ i j, f i j = -f j i)
    (e : ∀ i j, bin (i+1) i * lowerSum f (j+1) i =
      bin (j+1) j * lowerSum f (i+1) j)
    (a : ∃ i j, i+j=r ∧ f i j ≠ 0) :
    ∃ i j, i+j=r ∧ 4*i < r ∧ f i j ≠ 0 := by
  obtain ⟨a,b,t,h⟩ := a
  have ab : a ≠ b := fun eq => by subst b; exact h (neg_eq_self.mp (hf a a).symm)
  let l := (r+3)/4
  by_contra! z
  have low (i j : ℕ) (hij : i+j=r) (hi : i<l) : f i j=0 :=
    z i j hij (by unfold l at hi; omega)
  have hl : 1 ≤ l := by unfold l; omega
  have bnd : Band (halves f) r l (l-1) := by
    intro i j ij lt ne
    have ge : l ≤ i := by
      by_contra! bad
      apply ne
      exact sub_eq_zero.mp ((halves_eq hf i j).trans (low i j ij bad))
    unfold l at *
    omega
  have sy : ∀ i j, i+j=r → halves f i j = halves f j i := by
    apply bnd.initial
    intro k hk
    have kr : k < r := by unfold l at *; omega
    have y := low k (r-k) (by omega) (by omega)
    have x : f (r-k) k = 0 := by rw [hf,y,neg_zero]
    have u : lowerSum f (k+1) (r-k-1) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [low _ _ (by omega) (by omega),mul_zero]
    have b := e k (r-k-1)
    rw [u,mul_zero,show r-k-1+1=r-k by omega] at b
    have w := (mul_eq_zero.mp b).resolve_left (adjacent_ne k)
    have j := jump_flip (r-k) k (halves f)
    rw [halves_jump hf,w,show r-k+k=r by omega] at j
    simpa only [halves,x,y,zero_div,zero_add,neg_zero] using j
  exact h ((halves_eq hf a b).symm.trans (sub_eq_zero.mpr (sy a b t)))

namespace TriJac
variable (p : TriJac s F)
include p

theorem top_quarter (c : capped (m+1) F) (a : ∃ i j, F i (m+1) j ≠ 0) :
    ∃ i j, i+j+m=s ∧ 3*i<j ∧ j≤m+1 ∧ F i j m ≠ 0 := by
  obtain ⟨u,v,h⟩ := p.active c a
  have e : u+v+m=s := p.wt _ _ _ h
  obtain ⟨i,j,t,w,ne⟩ := quarter_detect (f:=level F m) (r:=u+v)
    (fun _ _ => p.skew _ _ _) (p.scale c) ⟨u,v,rfl,h⟩
  exact ⟨i,j,by omega,by omega,le_of_not_gt (fun bad => ne (c _ _ _ (Or.inr bad))),ne⟩

theorem peak (a : ∃ i j k, F i j k ≠ 0) :
    ∃ m, capped (m+1) F ∧ ∃ i j, F i (m+1) j ≠ 0 := by
  classical
  obtain ⟨x,y,z,h⟩ := a
  let v := (Finset.range (s+1)).filter fun j => ∃ i k, F i j k ≠ 0
  have mem (i j k : ℕ) (ne : F i j k ≠ 0) : j ∈ v :=
    mem_filter.mpr ⟨mem_range.mpr (by have := p.wt _ _ _ ne; omega),i,k,ne⟩
  have rev (i j k : ℕ) (ne : F i j k ≠ 0) : i ∈ v :=
    mem j i k (fun b => by apply ne; rw [p.skew,b,neg_zero])
  have hv : v.Nonempty := ⟨y,mem x y z h⟩
  have pos : v.max' hv ≠ 0 := by
    have := le_max' v _ (mem x y z h)
    have := le_max' v _ (rev x y z h)
    intro b
    have eq : x=y := by omega
    rw [eq] at h
    exact h (neg_eq_self.mp (p.skew y y z).symm)
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨m,?_,?_⟩
  · intro i j k bad
    by_contra ne
    have := le_max' v _ (mem i j k ne)
    have := le_max' v _ (rev i j k ne)
    omega
  · have t := (mem_filter.mp (max'_mem v hv)).2
    rw [e] at t
    exact t

theorem quarter (a : ∃ i j k, F i j k ≠ 0) :
    ∃ i j k, i+j+k=s ∧ 3*i < j ∧ j ≤ k+1 ∧ F i j k ≠ 0 := by
  obtain ⟨m,c,b⟩ := p.peak a
  obtain ⟨i,j,e,x,y,h⟩ := p.top_quarter c b
  exact ⟨i,j,m,e,x,y,h⟩

end TriJac

#print axioms TasakaFour.Column.Recovery.quarter_detect
#print axioms TasakaFour.Column.Recovery.TriJac.quarter

end
end TasakaFour.Column.Recovery
