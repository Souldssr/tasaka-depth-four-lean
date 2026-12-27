import FourLast

/-! # Column actions of X, Y, Z in the form with triangular sums -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
variable {n : ℕ}

theorem move_X (q : Rows n) (a b c d : ℕ) (t : a+b+c+d=n) :
    values ((X n).mulVecLin q) a b c d =
      values q a b d c + jump c d (fun i j => values q a b i j) := by
  let u : Quad n := ⟨a,b,c,d,t⟩
  have R := collect q c (c+d) (fun v => v.a=a ∧ v.b=b) Quad.c Quad.d
    (fun i j => values q a b i j) (by
      intro v hv; have := v.total; omega) (by
      intro v w hv hw he; have := v.total; have := w.total; apply Quad.ext <;> omega)
    (fun i j he => ⟨⟨a,b,i,j,by omega⟩,⟨rfl,rfl⟩,rfl⟩) (by
      intro v hv; rw [← hv.1,← hv.2]; exact (values_at q v).symm)
  rw [← jump_flip c d (fun i j => values q a b i j),← R]
  simp only [values,t,dite_eq_left]
  change (∑ v, X n u v * q v) = _
  simp only [X,Matrix.of_apply,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true]
  rfl

theorem move_Y (q : Rows n) (a b c d : ℕ) (t : a+b+c+d=n) :
    values ((Y n).mulVecLin q) a b c d =
      values q a c d b + jump b c (fun i j => values q a i j d) +
      jump b d (fun i j => values q a c i j) := by
  let u : Quad n := ⟨a,b,c,d,t⟩
  have M := collect q b (b+c) (fun v => v.a=a ∧ v.d=d) Quad.b Quad.c
    (fun i j => values q a i j d) (by
      intro v hv; have := v.total; omega) (by
      intro v w hv hw he; have := v.total; have := w.total; apply Quad.ext <;> omega)
    (fun i j he => ⟨⟨a,i,j,d,by omega⟩,⟨rfl,rfl⟩,rfl⟩) (by
      intro v hv; rw [← hv.1,← hv.2]; exact (values_at q v).symm)
  have R := collect q b (b+d) (fun v => v.a=a ∧ v.b=c) Quad.c Quad.d
    (fun i j => values q a c i j) (by
      intro v hv; have := v.total; omega) (by
      intro v w hv hw he; have := v.total; have := w.total; apply Quad.ext <;> omega)
    (fun i j he => ⟨⟨a,c,i,j,by omega⟩,⟨rfl,rfl⟩,rfl⟩) (by
      intro v hv; rw [← hv.1,← hv.2]; exact (values_at q v).symm)
  have e : values ((Y n).mulVecLin q) a b c d = values q a b c d +
      pair b (b+c) (fun i j => values q a i j d) +
      pair b (b+d) (fun i j => values q a c i j) := by
    rw [← M,← R]
    simp only [values,t,dite_eq_left]
    change (∑ v, Y n u v * q v) = _
    simp only [Y,Matrix.of_apply,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true]
    rfl
  linear_combination e + jump_flip b c (fun i j => values q a i j d) +
    jump_flip b d (fun i j => values q a c i j)

theorem move_Z (q : Rows n) (a b c d : ℕ) (t : a+b+c+d=n) :
    values ((Z n).mulVecLin q) a b c d = values q b c d a +
      jump a b (fun i j => values q i j c d) +
      jump a c (fun i j => values q b i j d) +
      jump a d (fun i j => values q b c i j) := by
  linear_combination column_Z q a b c d t + jump_flip a b (fun i j => values q i j c d) +
    jump_flip a c (fun i j => values q b i j d) + jump_flip a d (fun i j => values q b c i j)

#print axioms TasakaFour.Column.move_X
#print axioms TasakaFour.Column.move_Y
#print axioms TasakaFour.Column.move_Z
end
end TasakaFour.Column
