import FourThird

/-! # Reading a column of depth three from iterated commutators

The equations in this file are for the slice with fixed first index.
The strictly triangular identity comes from subtracting two equations
after moving the leading letter to the end.
-/
namespace TasakaFour.Column.Triple
noncomputable section
open Finset

abbrev Form := ℕ → ℕ → ℕ → ℚ

def Eqn (t : ℕ) (F : Form) : Prop :=
  ∀ a b c, a+b+c=t →
    F a b c + pair a (a+b) (fun i j => F i j c) +
      pair a (a+c) (fun i j => F b i j) = 0

def cut (F : Form) (i j k : ℕ) := F i j k - F k i j

/-- Evaluation of F on the Lie monomial [[i,j],k]. -/
def comm (F : Form) (i j k : ℕ) := cut F i j k - cut F j i k

variable {t : ℕ} {F : Form}

theorem flip (F : Form) (i j k : ℕ) : comm F i j k = -comm F j i k := by
  unfold comm
  ring

theorem sub_eqn (h : Eqn t F) (a b c : ℕ) (ht : a+b+c=t) :
    F a b c - F a c b +
      pair a (a+b) (fun i j => cut F i j c) -
      pair a (a+c) (fun i j => cut F i j b) = 0 := by
  have e := h a b c ht
  have e' := h a c b (by omega)
  simp only [pair,cut,mul_sub,sum_sub_distrib] at *
  linear_combination e - e'

theorem end_eqn (h : Eqn t F) (a b c : ℕ) (ht : a+b+c=t) :
    F b c a + jump a b (fun i j => F i j c) +
      jump a c (fun i j => F b i j) = 0 := by
  linear_combination h a b c ht - jump_flip a b (fun i j => F i j c)
    - jump_flip a c (fun i j => F b i j)

theorem compare_end (h : Eqn t F) (a b c : ℕ) (ht : a+b+c=t) :
    F b c a - F c b a =
      ∑ i ∈ range a, bin a i * (comm F i (a+b-i) c - comm F i (a+c-i) b) := by
  have e := end_eqn h a b c ht
  have e' := end_eqn h a c b (by omega)
  rw [← sub_eq_zero,show F b c a = -jump a b (fun i j => F i j c) -
      jump a c (fun i j => F b i j) by linear_combination e,
    show F c b a = -jump a c (fun i j => F i j b) -
      jump a b (fun i j => F c i j) by linear_combination e']
  simp only [jump,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_eq_zero
  intro i _
  unfold comm cut
  ring

theorem shift (h : Eqn t F) (a b c : ℕ) (ht : a+1+b+c=t)
    (hs : F b c (a+1) = F c b (a+1))
    (h₀ : ∀ i j k, i < a → comm F i j k = 0) :
    comm F a (b+1) c = comm F a (c+1) b := by
  have d := compare_end h (a+1) b c ht
  rw [hs,sub_self,sum_range_succ] at d
  have z : (∑ i ∈ range a, bin (a+1) i *
      (comm F i (a+1+b-i) c - comm F i (a+1+c-i) b)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [h₀ i _ _ this,h₀ i _ _ this,sub_zero,mul_zero]
  rw [z,zero_add,show a+1+b-a=b+1 by omega,show a+1+c-a=c+1 by omega] at d
  have pos : 0 < bin (a+1) a := by
    unfold bin
    exact_mod_cast Nat.choose_pos (by omega)
  exact sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left pos.ne')

theorem comm_zero (h : Eqn t F) (hs : ∀ i j k, F i j k ≠ 0 → i+j+k=t)
    (hc : ∀ i j k, comm F i j k = 0) : ∀ i j k, F i j k = 0 := by
  have sym (a b c : ℕ) : F a b c = F a c b := by
    by_cases ht : a+b+c=t
    · have e := sub_eqn h a b c ht
      have hs' (a s k : ℕ) : pair a s (fun i j => cut F i j k) = 0 :=
        pair_sym (g := fun i j => cut F i j k) (fun i j _ => sub_eq_zero.mp (hc i j k)) a
      rw [hs',hs',add_zero,sub_zero] at e
      exact sub_eq_zero.mp e
    have e (a b c : ℕ) (ht : a+b+c≠t) : F a b c=0 :=
      not_not.mp fun ne => ht (hs a b c ne)
    rw [e a b c ht,e a c b (by omega)]
  have left (i j k : ℕ) : F i j k = F j i k := by
    have e := hc i j k
    unfold comm cut at e
    rw [sym k i j] at e
    linear_combination e
  intro a b c
  by_contra ne
  have e := h a b c (hs a b c ne)
  rw [pair_sym (g := fun i j => F i j c) (fun i j _ => left i j c),
    pair_sym (g := fun i j => F b i j) (fun i j _ => sym b i j),add_zero,add_zero] at e
  exact ne e

#print axioms TasakaFour.Column.Triple.shift
#print axioms TasakaFour.Column.Triple.comm_zero
end
end TasakaFour.Column.Triple
