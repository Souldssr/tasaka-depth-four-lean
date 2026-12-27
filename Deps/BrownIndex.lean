import BrownBinomial
import Mathlib.LinearAlgebra.Matrix.Rank

/- The weight is 2*n+9.  A triple (a,b,c) labels (2a+3,2b+3,2c+3). -/
namespace BrownThree
noncomputable section
open Finset

@[ext] structure Idx (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  total : a + b + c = n
  deriving DecidableEq

variable {n : ℕ}

instance (n : ℕ) : Fintype (Idx n) :=
  Fintype.ofInjective (fun v : Idx n =>
    (⟨v.a, by have := v.total; omega⟩, ⟨v.b, by have := v.total; omega⟩) :
      Idx n → Fin (n+1) × Fin (n+1)) (by
        intro i j h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        have := i.total
        have := j.total
        apply Idx.ext <;> omega)

def U (n : ℕ) : Matrix (Idx n) (Idx n) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a then beta u.b v.b v.c else 0)

def W (n : ℕ) : Matrix (Idx n) (Idx n) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.c = u.c then beta u.a v.a v.b else 0) +
    (if v.a = u.b then beta u.a v.b v.c else 0)

def brownC (n : ℕ) : Matrix (Idx n) (Idx n) ℚ := U n * W n

theorem sum_first (a b c : ℕ) (h : a+b+c = n) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ v : Idx n, if v.a = a then F v.a v.b v.c else 0) =
      ∑ p ∈ range (b+c+1), F a p (b+c-p) := by
  rw [← sum_filter]
  refine sum_bij (fun v _ => v.b) ?_ ?_ ?_ ?_
  · intro v hv
    have := (mem_filter.mp hv).2
    have := v.total
    rw [mem_range]
    omega
  · intro v hv w hw eq
    have := (mem_filter.mp hv).2
    have := (mem_filter.mp hw).2
    have := v.total
    have := w.total
    apply Idx.ext <;> omega
  · intro p hp
    rw [mem_range] at hp
    exact ⟨⟨a,p,b+c-p,by omega⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro v hv
    have va := (mem_filter.mp hv).2
    have := v.total
    rw [va,show b+c-v.b = v.c by omega]

theorem sum_last (a b c : ℕ) (h : a+b+c = n) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ v : Idx n, if v.c = c then F v.a v.b v.c else 0) =
      ∑ p ∈ range (a+b+1), F p (a+b-p) c := by
  rw [← sum_filter]
  refine sum_bij (fun v _ => v.a) ?_ ?_ ?_ ?_
  · intro v hv
    have := (mem_filter.mp hv).2
    have := v.total
    rw [mem_range]
    omega
  · intro v hv w hw eq
    have := (mem_filter.mp hv).2
    have := (mem_filter.mp hw).2
    have := v.total
    have := w.total
    apply Idx.ext <;> omega
  · intro p hp
    rw [mem_range] at hp
    exact ⟨⟨p,a+b-p,c,by omega⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro v hv
    have vc := (mem_filter.mp hv).2
    have := v.total
    rw [vc,show a+b-v.a = v.b by omega]

end
end BrownThree
