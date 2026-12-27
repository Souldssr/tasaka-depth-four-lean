import FourModZ

/-! # Evaluating each row using three one-dimensional sums -/
namespace TasakaFour.Packed
open Finset
variable {n : ℕ}

def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumUp f k + f k

theorem sumUp_eq (f : ℕ → ℕ) (k : ℕ) :
    sumUp f k = ∑ i : Fin k, f i.val := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih =>
    rw [sumUp,ih,Fin.sum_univ_castSucc]
    rfl

theorem stretch (k : ℕ) (ι : Fin (k+1) → Quad n) (p : Quad n → Prop)
    [DecidablePred p] (read : Quad n → ℕ) (f : Quad n → ℕ) (g : ℕ → ℕ)
    (a : ∀ i, p (ι i)) (b : ∀ i, read (ι i) = i.val)
    (c : ∀ u, p u → ∃ i, ι i = u) (d : ∀ i, f (ι i) = g i.val) :
    (∑ u, if p u then f u else 0) = sumUp g (k+1) := by
  rw [← sum_filter,sumUp_eq]
  symm
  refine sum_bij (fun i _ => ι i) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,a i⟩
  · intro i _ j _ e
    exact Fin.ext ((b i).symm.trans ((congrArg read e).trans (b j)))
  · intro u hu
    obtain ⟨i,rfl⟩ := c u (mem_filter.mp hu).2
    exact ⟨i,mem_univ _,rfl⟩
  · exact fun i _ => (d i).symm

abbrev Table := ℕ → ℕ → ℕ → ℕ

def tab (v : Table) (i : Quad n) := v i.a i.b i.c

def rowValue (p : ℕ) (v : Table) (a b c d : ℕ) : ℕ :=
  v a b c +
    sumUp (fun i => betaMod p a i (a+b-i) * v i (a+b-i) c) (a+b+1) +
    sumUp (fun i => betaMod p a i (a+c-i) * v b i (a+c-i)) (a+c+1) +
    sumUp (fun i => betaMod p a i (a+d-i) * v b c i) (a+d+1)

theorem row_eq (p : ℕ) (v : Table) (u : Quad n) :
    (∑ j, natZ p u j * tab v j) = rowValue p v u.a u.b u.c u.d := by
  have := u.total
  simp only [natZ,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    rowValue]
  congr 1
  · congr 1
    · congr 1
      · refine stretch (n:=n) (u.a+u.b) (fun i => ⟨i.val,u.a+u.b-i.val,u.c,u.d,by omega⟩)
          _ Quad.a _ _ (by intro; exact ⟨rfl,rfl⟩) (fun _ => rfl) ?_ (fun _ => rfl)
        rintro j ⟨h,k⟩
        have := j.total
        refine ⟨⟨j.a,by omega⟩,?_⟩
        apply Quad.ext <;> dsimp <;> omega
    · refine stretch (n:=n) (u.a+u.c) (fun i => ⟨u.b,i.val,u.a+u.c-i.val,u.d,by omega⟩)
        _ Quad.b _ _ (by intro; exact ⟨rfl,rfl⟩) (fun _ => rfl) ?_ (fun _ => rfl)
      rintro j ⟨h,k⟩
      have := j.total
      refine ⟨⟨j.b,by omega⟩,?_⟩
      apply Quad.ext <;> dsimp <;> omega
  · refine stretch (n:=n) (u.a+u.d) (fun i => ⟨u.b,u.c,i.val,u.a+u.d-i.val,by omega⟩)
      _ Quad.c _ _ (by intro; exact ⟨rfl,rfl⟩) (fun _ => rfl) ?_ (fun _ => rfl)
    rintro j ⟨h,k⟩
    have := j.total
    refine ⟨⟨j.c,by omega⟩,?_⟩
    apply Quad.ext <;> dsimp <;> omega

end TasakaFour.Packed
