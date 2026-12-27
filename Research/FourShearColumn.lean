import FourShearBin
import BrownInclude
import BrownMaximum

/-! # The matrix version of the mixed-parity lemma -/
namespace TasakaFour.Mixed
noncomputable section
open Finset BrownThree
variable {n : ℕ}
abbrev Data := Column.Triple.Form

def model (n : ℕ) (f : Data) := encode n (weight f n)

theorem model_at (n : ℕ) (f : Data) (x y z : ℂ) :
    model n f x y z = ∑ u : Idx n, (weight f n u : ℂ) * mon u x y z := rfl

theorem model_diag (n : ℕ) (f : Data) (x y z : ℂ) :
    model n (diag f) x y z = model n f y x z - model n f x y z := by
  rw [model_at,model_at,model_at,← (exchange n).sum_comp
    (fun u => (weight f n u : ℂ) * mon u y x z),← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  dsimp only [weight,diag,exchange,mon,wt,Equiv.coe_fn_mk]
  push_cast
  ring

theorem model_skew (n : ℕ) (f : Data) : Skew (model n (diag f)) := by
  refine ⟨encode_poly3 _,?_,?_,?_,?_⟩
  · intro x y z
    rw [model_diag,model_diag]
    ring
  · intro x y z
    simp only [model_at,mon,powE_neg]
  · intro x y z
    simp only [model_at,mon,powE_neg]
  · intro x z
    simp [model_at,mon,powE_zero]

theorem model_lift (n : ℕ) (f : Data) : HasLift (model n f) :=
  HasLift.sum (s := univ) (f := fun u : Idx n => fun x y z =>
    (weight f n u : ℂ) * mon u x y z)
    (fun _ _ => lift_monomial _ _ _ _)

private theorem extract_mon (f : Data) (u : Idx n) (x y z : ℂ) :
    ∑ v : Idx n, ((if u.c = v.c then (weight f n u : ℂ) *
        ((Column.bin u.a v.b - Column.bin u.b v.b : ℚ) : ℂ) else 0) * mon v x y z) =
      (weight f n u : ℂ) *
        ((powE u.b x * evenShift u.a y x - powE u.a x * evenShift u.b y x) * powE u.c z) := by
  simp only [ite_mul,zero_mul,eq_comm (a := u.c),mon]
  rw [sum_last _ _ _ u.total (fun a b c => (weight f n u : ℂ) *
    ((Column.bin u.a b - Column.bin u.b b : ℚ) : ℂ) * (powE a x * (powE b y * powE c z))),
    ← row_pair,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem model_tilt (n : ℕ) (f : Data) (x y z : ℂ) :
    model n (tilt f) x y z = along (model n (diag f)) x y z := by
  rw [model_at]
  simp only [extract,sum_mul]
  rw [sum_comm]
  rw [along,model_diag,model_diag]
  simp only [extract_mon,model_at,← sum_sub_distrib,← sum_add_distrib,
    Finset.sum_div]
  apply sum_congr rfl
  intro u _
  unfold mon evenShift
  ring

theorem detect_column (f : Data)
    (h : ∀ a b c, a+b+c=n → tilt f a b c = tilt f a c b)
    (i j k : ℕ) (ht : i+j+k=n) : f i j k = f j i k := by
  have r : weight (tilt f) n = (weight (tilt f) n) ∘ back n := by
    funext u
    dsimp only [weight,Function.comp_apply,back,Equiv.coe_fn_mk,wt]
    rw [h _ _ _ u.total]
    ring
  have s (x y z : ℂ) : along (model n (diag f)) x y z = along (model n (diag f)) x z y := by
    rw [← model_tilt,← model_tilt]
    unfold model
    exact (congrArg (fun w => encode n w x y z) r).trans (encode_back _ _ _ _)
  have e : weight (diag f) n = 0 := by
    apply encode_inj
    rw [map_zero]
    funext x y z
    exact detect (model_skew n f) (model_lift _ _) s x y z
  have v : (f j i k - f i j k) / wt i j k = 0 := congrFun e ⟨i,j,k,ht⟩
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp v).resolve_right (wt_ne i j k))).symm

#print axioms TasakaFour.Mixed.model_tilt
#print axioms TasakaFour.Mixed.detect_column
end
end TasakaFour.Mixed
