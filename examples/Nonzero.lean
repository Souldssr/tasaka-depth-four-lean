import FourAudit

/-!
# A nonzero image at every even weight N ≥ 18

This is a separate test of the polynomial statement. In weight N = 2k+18,
the input is x² y² (x²-y²)³ z² w^(2k+2). Its image has coefficient -1
at (9,3,2k+3,3), computed without invoking injectivity.
-/
namespace TasakaSpec.Example
noncomputable section
open TasakaFour hiding X
open MvPolynomial Finset
variable {n : ℕ}

def P (k : ℕ) : Poly :=
  X 0^2 * X 1^2 * (X 0^2 - X 1^2)^3 * X 2^2 * X 3^(2*(k+1))

def a (k : ℕ) : Quad (k+3) := ⟨3,0,0,k,by omega⟩
def b (k : ℕ) : Quad (k+3) := ⟨2,1,0,k,by omega⟩
def c (k : ℕ) : Quad (k+3) := ⟨1,2,0,k,by omega⟩
def d (k : ℕ) : Quad (k+3) := ⟨0,3,0,k,by omega⟩
def target (k : ℕ) : Quad (k+3) := ⟨3,0,k,0,by omega⟩

theorem target_coordinates (k : ℕ) :
    (fun i => ((label (k+3) (target k)).val i).val) = ![9,3,2*k+3,3] := by
  funext i
  fin_cases i <;> rfl

def atom (u : Quad n) (r : ℚ) (v : S (2*n+12)) := if label n u = v then r else 0

def row (k : ℕ) (v : S (2*(k+3)+12)) :=
  atom (a k) 1 v + atom (b k) (-3) v + atom (c k) 3 v + atom (d k) (-1) v

private theorem expand_one (u : Quad n) (r : ℚ) :
    (∑ v : S (2*n+12), monomial (powers v) (atom u r v)) =
      C r * (X 0^(2*(u.a+1)) * rest u 1 2 3) := by
  have e : Finsupp.single 0 (2*(u.a+1)) + base u 1 2 3 = deg u := by
    rw [ext₄]
    norm_num [deg,base,Finsupp.single_apply]
  simp only [atom,apply_ite (monomial _),map_zero,sum_ite_eq,mem_univ,ite_true,powers_label]
  rw [rest_eq,X_pow_eq_monomial,monomial_mul_monomial,one_mul,e,C_mul_monomial,mul_one]

theorem expand (k : ℕ) :
    P k = ∑ v : S (2*(k+3)+12), monomial (powers v) (row k v) := by
  simp only [row,map_add,sum_add_distrib,expand_one,a,b,c,d,rest,P,map_one,map_neg,map_ofNat]
  ring

theorem mem (k : ℕ) : P k ∈ W (2*k+18) := by
  refine ⟨⟨row k,expand k⟩,?_⟩
  simp [P]
  ring

private theorem eval_one (u v : Quad n) (r : ℚ) :
    (∑ t, atom u r t * (E (2*n+12) - 1) t (label n v)) =
    r * ((if v.c = u.c ∧ v.d = u.d then BrownThree.beta u.a v.a v.b else 0) +
         (if v.a = u.b ∧ v.d = u.d then BrownThree.beta u.a v.b v.c else 0) +
         (if v.a = u.b ∧ v.b = u.c then BrownThree.beta u.a v.c v.d else 0)) := by
  simp only [atom,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Matrix.sub_apply,Matrix.one_apply,(label n).injective.eq_iff,compressed_entry,Z,Matrix.of_apply]
  ring

theorem coefficient (k : ℕ) :
    imageRow (2*k+18) (P k) (label (k+3) (target k)) = -1 := by
  change imageRow (2*(k+3)+12) (P k) (label (k+3) (target k)) = -1
  rw [imageRow,expand,recover,Matrix.vecMul,dotProduct]
  simp only [row,add_mul,sum_add_distrib,eval_one]
  cases k with
  | zero => norm_num [a,b,c,d,target,BrownThree.beta,Nat.choose]
  | succ k =>
    have h : Nat.choose 2 (2*(k+1+1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    norm_num [a,b,c,d,target,BrownThree.beta,h]

theorem nonzero (N : ℕ) (h : Even N) (hn : 18 ≤ N) :
    ∃ Q ∈ W N, imageRow N Q ≠ 0 ∧ Matrix.vecMul (imageRow N Q) (E N) = 0 := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k, N = 2*k+18 := ⟨j-9,by omega⟩
  refine ⟨P k, mem k,?_,well_defined _ (mem k)⟩
  intro zero
  have e := coefficient k
  rw [zero,Pi.zero_apply] at e
  norm_num at e

#check TasakaSpec.Example.target_coordinates
#check TasakaSpec.Example.coefficient
#check TasakaSpec.Example.nonzero
#print axioms TasakaSpec.Example.target_coordinates
#print axioms TasakaSpec.Example.mem
#print axioms TasakaSpec.Example.coefficient
#print axioms TasakaSpec.Example.nonzero

end
end TasakaSpec.Example
