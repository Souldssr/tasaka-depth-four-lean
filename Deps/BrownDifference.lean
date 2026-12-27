import BrownHom

/- Polynomial antiderivatives for translations in one variable. -/
namespace BrownThree
noncomputable section
open Finset
variable {d : ℕ} {f g : Q3}

def diffY (f : Q3) : Q3 := fun x y z => f x y z - f (x+y) y z

def Primitive (d : ℕ) (f : Q3) : Prop := ∃ g, H d g ∧ diffY g = f

theorem Primitive.add (hf : Primitive d f) (hg : Primitive d g) :
    Primitive d (fun x y z => f x y z + g x y z) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  refine ⟨_,ha.add hb,?_⟩
  funext x y z
  unfold diffY
  ring

theorem Primitive.scale (hf : Primitive d f) (t : ℚ) :
    Primitive d (fun x y z => t * f x y z) := by
  obtain ⟨a,ha,rfl⟩ := hf
  refine ⟨_,ha.scale t,?_⟩
  funext x y z
  exact (mul_sub _ _ _).symm

theorem Primitive.zero (d : ℕ) : Primitive d (fun _ _ _ => 0) :=
  ⟨_,H.zero,by funext x y z; simp [diffY]⟩

theorem Primitive.sum {ι : Type} (s : Finset ι) (F : ι → Q3)
    (h : ∀ i ∈ s, Primitive d (F i)) :
    Primitive d (fun x y z => ∑ i ∈ s, F i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Primitive.zero d
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Primitive.monomial (a b c : ℕ) (hb : 0 < b) (h : a+b+c=d) :
    Primitive d (fun x y z => x^a * (y^b * z^c)) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    let t (i : ℕ) : Q3 := fun x y z =>
      (Nat.choose (a+1) i : ℚ) * (x^i * (y^(a+b-i) * z^c))
    have lo : Primitive d (fun x y z => ∑ i ∈ range a, t i x y z) := by
      apply Primitive.sum
      intro i hi
      rw [mem_range] at hi
      exact (ih i hi (a+b-i) (by omega) (by omega)).scale _
    have tot : Primitive d (fun x y z => ∑ i ∈ range (a+1), t i x y z) := by
      refine ⟨_,(H.mono (a+1) (b-1) c (show a+1+(b-1)+c=d by omega)).neg,?_⟩
      funext x y z
      unfold diffY
      dsimp only
      rw [add_pow,sum_range_succ]
      simp only [Nat.choose_self, Nat.sub_self,pow_zero,mul_one,Nat.cast_one]
      rw [add_mul, sum_mul]
      have eq : (∑ i ∈ range (a+1),
            x^i * y^(a+1-i) * ((a+1).choose i : ℚ) * (y^(b-1) * z^c)) =
          ∑ i ∈ range (a+1), t i x y z := by
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        unfold t
        rw [show a+b-i = a+1-i+(b-1) by omega,pow_add]
        ring
      rw [eq]
      ring
    have top := (tot.add (lo.scale (-1))).scale ((a:ℚ)+1)⁻¹
    convert top using 1
    funext x y z
    rw [sum_range_succ]
    unfold t
    rw [Nat.choose_succ_self_right,show a+b-a=b by omega,Nat.cast_succ]
    have hne : (a:ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem H.primitive (hf : H d f) (h0 : ∀ x z, f x 0 z = 0) : Primitive d f := by
  suffices Primitive d (fun x y z => f x y z - f x 0 z) by
    simpa only [h0,sub_zero] using this
  clear h0
  induction hf with
  | zero => simpa only [sub_zero] using Primitive.zero d
  | add _ _ ha hb =>
    convert ha.add hb using 1
    funext x y z
    ring
  | atom a b c r h =>
    by_cases hb : b=0
    · subst b
      simpa only [pow_zero,sub_self] using Primitive.zero d
    · simp only [zero_pow hb,zero_mul,mul_zero,sub_zero]
      exact (Primitive.monomial a b c (Nat.pos_of_ne_zero hb) h).scale r

theorem H.period (hf : H d f) (h : ∀ x y z, f (x+y) y z = f x y z)
    (x y z : ℚ) : f x y z = f 0 y z := by
  have hl : ∀ b : ℚ, b ≠ 0 → f x b z = f 0 b z := by
    intro b hb
    have g := hf.sub (hf.comp H.zero H.yy H.zz)
    have hz (n : ℕ) : f ((n:ℚ)*b) b z = f 0 b z := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,h,ih]
    have e := g.specialize 0 b z b 0 0 (by
      intro n
      simp only [zero_add,mul_zero,add_zero,hz n,sub_self]) (x/b)
    simpa only [zero_add,mul_zero,add_zero,div_mul_cancel₀ _ hb,sub_eq_zero] using e
  have g := hf.sub (hf.comp H.zero H.yy H.zz)
  have e := g.specialize x 1 z 0 1 0 (by
    intro n
    simp only [mul_zero,add_zero,mul_one,sub_eq_zero]
    exact hl _ (by positivity)) (y-1)
  simpa only [mul_zero,add_zero,mul_one,add_sub_cancel,sub_eq_zero,show 1+(y-1)=y by ring] using e

end
end BrownThree
