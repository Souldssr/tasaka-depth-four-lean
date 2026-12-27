import FourPrimitiveMatrix

/-! # Sparse evaluation of the Lie rank witness -/
namespace TasakaFour.Packed
open Finset
variable {n : ℕ}

def valueX (p : ℕ) (v : Table) (a b c d : ℕ) : ℕ :=
  v a b c + sumUp (fun i => betaMod p c i (c+d-i) * v a b i) (c+d+1)

def valueY (p : ℕ) (v : Table) (a b c d : ℕ) : ℕ :=
  v a b c +
    sumUp (fun i => betaMod p b i (b+c-i) * v a i (b+c-i)) (b+c+1) +
    sumUp (fun i => betaMod p b i (b+d-i) * v a c i) (b+d+1)

theorem xValue_eq (p : ℕ) (v : Table) (u : Quad n) :
    (∑ j, natX p n u j * tab v j) = valueX p v u.a u.b u.c u.d := by
  have := u.total
  simp only [natX,Matrix.of_apply,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true,valueX]
  congr 1
  refine stretch (n:=n) (u.c+u.d) (fun i => ⟨u.a,u.b,i.val,u.c+u.d-i.val,by omega⟩)
    _ Quad.c _ _ (by intro; exact ⟨rfl,rfl⟩) (fun _ => rfl) ?_ (fun _ => rfl)
  rintro j ⟨h,k⟩
  have := j.total
  refine ⟨⟨j.c,by omega⟩,?_⟩
  apply Quad.ext <;> dsimp <;> omega

theorem yValue_eq (p : ℕ) (v : Table) (u : Quad n) :
    (∑ j, natY p n u j * tab v j) = valueY p v u.a u.b u.c u.d := by
  have := u.total
  simp only [natY,Matrix.of_apply,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true,valueY]
  congr 1
  · congr 1
    refine stretch (n:=n) (u.b+u.c) (fun i => ⟨u.a,i.val,u.b+u.c-i.val,u.d,by omega⟩)
      _ Quad.b _ _ (by intro; exact ⟨rfl,rfl⟩) (fun _ => rfl) ?_ (fun _ => rfl)
    rintro j ⟨h,k⟩
    have := j.total
    refine ⟨⟨j.b,by omega⟩,?_⟩
    apply Quad.ext <;> dsimp <;> omega
  · refine stretch (n:=n) (u.b+u.d) (fun i => ⟨u.a,u.c,i.val,u.b+u.d-i.val,by omega⟩)
      _ Quad.c _ _ (by intro; exact ⟨rfl,rfl⟩) (fun _ => rfl) ?_ (fun _ => rfl)
    rintro j ⟨h,k⟩
    have := j.total
    refine ⟨⟨j.c,by omega⟩,?_⟩
    apply Quad.ext <;> dsimp <;> omega

/-- Evaluate the indices before entering the next table. -/
def strict (v : Table) (a b c : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) (a+1) 0 fun i =>
    Nat.casesOn (motive := fun _ => ℕ) (b+1) 0 fun j =>
      Nat.casesOn (motive := fun _ => ℕ) (c+1) 0 fun k => v i j k

def via (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Table :=
  strict (fun a b c => f a b c (n-a-b-c))

theorem via_eq (f : ℕ → ℕ → ℕ → ℕ → ℕ) (u : Quad n) :
    tab (via n f) u = f u.a u.b u.c u.d := by
  change f _ _ _ (n-u.a-u.b-u.c) = _
  rw [show n-u.a-u.b-u.c = u.d by have := u.total; omega]

def lieValue (p n : ℕ) (v : Table) :=
  valueD p (via n (valueX p (via n (valueY p (via n (rowValue p (strict v)))))))

theorem lieValue_eq (p : ℕ) (v : Table) (u : Quad n) :
    (∑ j, natLie p n u j * tab v j) = lieValue p n v u.a u.b u.c u.d := by
  have eZ (t : Table) : (Matrix.of (natZ (n:=n) p)).mulVec (tab t) =
      tab (via n (rowValue p t)) := by
    funext i
    exact (row_eq p t i).trans (via_eq _ i).symm
  have eY (t : Table) : (natY p n).mulVec (tab t) = tab (via n (valueY p t)) := by
    funext i
    exact (yValue_eq p t i).trans (via_eq _ i).symm
  have eX (t : Table) : (natX p n).mulVec (tab t) = tab (via n (valueX p t)) := by
    funext i
    exact (xValue_eq p t i).trans (via_eq _ i).symm
  change (natLie p n).mulVec (tab (strict v)) u = _
  rw [natLie,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,eZ,eY,eX]
  exact dValue_eq p _ u

end TasakaFour.Packed
