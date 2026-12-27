import FourEvenInsertion

/-! # The fourth matrix factor is the reduced insertion on three letters -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

private theorem collect (q : Quad n → ℂ) (a S : ℕ)
    (p : Quad n → Prop) [DecidablePred p] (x y : Quad n → ℕ) (g : ℕ → ℕ → ℂ)
    (total : ∀ v, p v → x v + y v = S)
    (inj : ∀ v w, p v → p w → x v = x w → v = w)
    (surj : ∀ i j, i+j=S → ∃ v, p v ∧ x v = i)
    (val : ∀ v, p v → q v = g (x v) (y v)) :
    (∑ v, (if p v then (beta a (x v) (y v) : ℂ) else 0) * q v) =
    ∑ i ∈ range (S+1), (beta a i (S-i) : ℂ) * g i (S-i) := by
  simp only [ite_mul,zero_mul,← sum_filter]
  apply sum_bij (fun v _ => x v)
  · intro v hv
    have h := total v (mem_filter.mp hv).2
    rw [mem_range]
    omega
  · exact fun v hv w hw => inj v w (mem_filter.mp hv).2 (mem_filter.mp hw).2
  · intro i hi
    have := mem_range.mp hi
    obtain ⟨v,hv,hx⟩ := surj i (S-i) (by omega)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,hx⟩
  · intro v hv
    have hp := (mem_filter.mp hv).2
    have t := total v hp
    rw [show S-x v = y v by omega,val v hp]

private theorem cast_if (p : Prop) [Decidable p] (t : ℚ) :
    ((if p then t else 0 : ℚ) : ℂ) = if p then (t : ℂ) else 0 := by
  split <;> simp

theorem step_row (u : Quad n) (x y z w : ℂ) :
    (∑ v, (Z n u v : ℂ) * mono v x y z w) =
    fourStep u.a (fun i j k => powE u.b i * (powE u.c j * powE u.d k)) x y z w := by
  let q : Quad n → ℂ := fun v => mono v x y z w
  have h := u.total
  have e := collect q u.a (u.a+u.b) (fun v => v.c=u.c ∧ v.d=u.d) Quad.a Quad.b
    (fun i j => powE i x * (powE j y * (powE u.c z * powE u.d w)))
    (by intro v p; have := v.total; omega)
    (by intro v r p t i; have := v.total; have := r.total; apply Quad.ext <;> omega)
    (fun i j ij => ⟨⟨i,j,u.c,u.d,by omega⟩,⟨rfl,rfl⟩,rfl⟩)
    (by intro v p; rw [← p.1,← p.2]; rfl)
  have f := collect q u.a (u.a+u.c) (fun v => v.a=u.b ∧ v.d=u.d) Quad.b Quad.c
    (fun i j => powE u.b x * (powE i y * (powE j z * powE u.d w)))
    (by intro v p; have := v.total; omega)
    (by intro v r p t i; have := v.total; have := r.total; apply Quad.ext <;> omega)
    (fun i j ij => ⟨⟨u.b,i,j,u.d,by omega⟩,⟨rfl,rfl⟩,rfl⟩)
    (by intro v p; rw [← p.1,← p.2]; rfl)
  have g := collect q u.a (u.a+u.d) (fun v => v.a=u.b ∧ v.b=u.c) Quad.c Quad.d
    (fun i j => powE u.b x * (powE u.c y * (powE i z * powE j w)))
    (by intro v p; have := v.total; omega)
    (by intro v r p t i; have := v.total; have := r.total; apply Quad.ext <;> omega)
    (fun i j ij => ⟨⟨u.b,u.c,i,j,by omega⟩,⟨rfl,rfl⟩,rfl⟩)
    (by intro v p; rw [← p.1,← p.2]; rfl)
  change (∑ v, (Z n u v : ℂ) * q v) = _
  simp only [Z, Matrix.of_apply, Rat.cast_add, cast_if, Rat.cast_one, add_mul, sum_add_distrib]
  rw [e,f,g,step_mono]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [q,mono,correction_sum,sum_mul,mul_sum]
  congr 1
  · congr 1
    · congr 1
      apply sum_congr rfl
      intro j _
      ring
    apply sum_congr rfl
    intro j _
    ring
  apply sum_congr rfl
  intro j _
  ring

theorem form_step (r : Rows n) (x y z w : ℂ) :
    form ((Z n).vecMulLinear r) x y z w =
    ∑ i : Head n, fourStep i.val (encode _ (sectionAt r i)) x y z w := by
  change (∑ v, ((Z n).vecMulLinear r v : ℂ) * mono v x y z w) = _
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,Rat.cast_sum,Rat.cast_mul,
    sum_mul,mul_assoc]
  rw [sum_comm,← (blocks n).sum_comp,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  have v : encode _ (sectionAt r i) = fun u v t =>
      ∑ j, (sectionAt r i j : ℂ) * mon j u v t := by
    funext u v t
    rw [encode,combine_eval]
  rw [v,four_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,step_row]
  rfl

#print axioms TasakaFour.EvenRows.step_row
#print axioms TasakaFour.EvenRows.form_step
end
end TasakaFour.EvenRows
