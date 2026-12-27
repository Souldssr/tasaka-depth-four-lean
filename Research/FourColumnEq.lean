import FourColumnTest

/-! # The three binomial sums in the right-kernel equation -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
variable {n : ℕ}

abbrev Tensor := ℕ → ℕ → ℕ → ℕ → ℚ
abbrev Slice := ℕ → ℕ → ℚ

def values (q : Rows n) : Tensor := fun a b c d =>
  if h : a+b+c+d = n then q ⟨a,b,c,d,h⟩ else 0

theorem values_at (q : Rows n) (u : Quad n) : values q u.a u.b u.c u.d = q u := by
  simp [values,u.total]

def pair (a S : ℕ) (g : Slice) : ℚ :=
  ∑ i ∈ range (S+1), beta a i (S-i) * g i (S-i)

theorem pair_skew (a S : ℕ) (g : Slice) :
    pair a S g = ∑ i ∈ (range (S+1)).filter (fun i => i < S-i),
      beta a i (S-i) * (g i (S-i) - g (S-i) i) := by
  let f (i : ℕ) := beta a i (S-i) * g i (S-i)
  let l (i : ℕ) := if i < S-i then f i else 0
  let r (i : ℕ) := if S-i < i then f i else 0
  have split (i : ℕ) : f i = l i + r i := by
    rcases lt_trichotomy i (S-i) with h|h|h
    · simp [l,r,h,h.not_gt]
    · have hh : S-i = i := h.symm
      simp [l,r,f,hh,BrownThree.beta]
    · simp [l,r,h,h.not_gt]
  have rev : ∑ i ∈ range (S+1), r (S-i) = ∑ i ∈ range (S+1), r i := by
    simpa using sum_range_reflect r (S+1)
  change ∑ i ∈ range (S+1), f i = _
  rw [sum_congr rfl (fun i (_ : i ∈ range (S+1)) => split i),
    sum_add_distrib,← rev,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he : S-(S-i) = i := by omega
  unfold l r f
  rw [he]
  split
  · unfold BrownThree.beta
    ring
  · ring

theorem pair_sym {g : Slice} {S : ℕ}
    (h : ∀ i j, i+j=S → g i j = g j i) (a : ℕ) : pair a S g = 0 := by
  rw [pair_skew]
  apply sum_eq_zero
  intro i hi
  have := (mem_filter.mp hi).2
  rw [h i (S-i) (by omega),sub_self,mul_zero]

def Equation (n : ℕ) (q : Tensor) : Prop :=
  ∀ a b c d, a+b+c+d = n →
  q a b c d +
    pair a (a+b) (fun i j => q i j c d) +
    pair a (a+c) (fun i j => q b i j d) +
    pair a (a+d) (fun i j => q b c i j) = 0

theorem collect (q : Rows n) (a S : ℕ)
    (p : Quad n → Prop) [DecidablePred p] (x y : Quad n → ℕ) (g : Slice)
    (total : ∀ v, p v → x v + y v = S)
    (inj : ∀ v w, p v → p w → x v = x w → v = w)
    (surj : ∀ i j, i+j=S → ∃ v, p v ∧ x v = i)
    (val : ∀ v, p v → q v = g (x v) (y v)) :
    (∑ v, (if p v then beta a (x v) (y v) else 0) * q v) = pair a S g := by
  simp only [ite_mul,zero_mul,← sum_filter]
  unfold pair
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

theorem column_Z (q : Rows n) (a b c d : ℕ) (t : a+b+c+d=n) :
    values ((Z n).mulVecLin q) a b c d = values q a b c d +
      pair a (a+b) (fun i j => values q i j c d) +
      pair a (a+c) (fun i j => values q b i j d) +
      pair a (a+d) (fun i j => values q b c i j) := by
  let u : Quad n := ⟨a,b,c,d,t⟩
  have L := collect q a (a+b) (fun v => v.c=c ∧ v.d=d) Quad.a Quad.b
    (fun i j => values q i j c d) (by
      intro v hv; have := v.total; omega) (by
      intro v w hv hw he; have := v.total; have := w.total; apply Quad.ext <;> omega)
    (fun i j he => ⟨⟨i,j,c,d,by omega⟩,⟨rfl,rfl⟩,rfl⟩) (by
      intro v hv; rw [← hv.1,← hv.2]; exact (values_at q v).symm)
  have M := collect q a (a+c) (fun v => v.a=b ∧ v.d=d) Quad.b Quad.c
    (fun i j => values q b i j d) (by
      intro v hv; have := v.total; omega) (by
      intro v w hv hw he; have := v.total; have := w.total; apply Quad.ext <;> omega)
    (fun i j he => ⟨⟨b,i,j,d,by omega⟩,⟨rfl,rfl⟩,rfl⟩) (by
      intro v hv; rw [← hv.1,← hv.2]; exact (values_at q v).symm)
  have R := collect q a (a+d) (fun v => v.a=b ∧ v.b=c) Quad.c Quad.d
    (fun i j => values q b c i j) (by
      intro v hv; have := v.total; omega) (by
      intro v w hv hw he; have := v.total; have := w.total; apply Quad.ext <;> omega)
    (fun i j he => ⟨⟨b,c,i,j,by omega⟩,⟨rfl,rfl⟩,rfl⟩) (by
      intro v hv; rw [← hv.1,← hv.2]; exact (values_at q v).symm)
  rw [← L,← M,← R]
  simp only [values,t,dite_eq_left]
  change (∑ v, Z n u v * q v) = _
  simp only [Z,Matrix.of_apply,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true]
  rfl

theorem equation_of_column {q : Rows n} (h : Vanishes (Z n) q) : Equation n (values q) := by
  intro a b c d t
  rw [← column_Z q a b c d t,vanishes_iff.mp h]
  simp [values]

#print axioms TasakaFour.Column.equation_of_column
end
end TasakaFour.Column
