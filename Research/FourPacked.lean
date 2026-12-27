import FourRank

/-! # Natural number certificates with several entries per integer

A base 2^w expansion can be used for many scalar equations at once.
The mask condition bounds every digit and rules out hidden carries.
-/

namespace TasakaFour.Packed
open Finset
variable {r w m : ℕ}

def pack (w : ℕ) {r : ℕ} (a : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, a i * (2^w)^i.val

def mask (w m r : ℕ) : ℕ := m * (((2^w)^r - 1) / (2^w - 1))

def Fits (w m r x : ℕ) : Prop := x &&& mask w m r = x

theorem mask_zero (w m : ℕ) : mask w m 0 = 0 := by
  simp [mask]

theorem mask_succ (hw : 0 < w) :
    mask w m (r+1) = m + 2^w * mask w m r := by
  have h : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  have g (s : ℕ) : (2^w)^s - 1 = (2^w - 1) * ∑ j ∈ range s, (2^w)^j := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hp : 0 < (2^w)^s := by positivity
      rw [sum_range_succ,mul_add,← ih,pow_succ,Nat.sub_mul]
      rw [one_mul,mul_comm (2^w) ((2^w)^s)]
      have := Nat.le_mul_of_pos_right ((2^w)^s) (by omega : 0 < 2^w)
      omega
  rw [mask,mask,g (r+1),g r,Nat.mul_div_cancel_left _ (by omega : 0 < 2^w - 1),
    Nat.mul_div_cancel_left _ (by omega : 0 < 2^w - 1)]
  rw [sum_range_succ']
  simp only [pow_succ,pow_zero]
  rw [← sum_mul]
  ring

theorem pack_cons (a : Fin (r+1) → ℕ) :
    pack w a = a 0 + 2^w * pack w (fun i : Fin r => a i.succ) := by
  rw [pack,Fin.sum_univ_succ,pack,mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  apply congrArg (_ + ·)
  exact sum_congr rfl fun i _ => by ring

theorem unpack {x : ℕ} (hw : 0 < w) (hm : m < 2^w) (hx : Fits w m r x) :
    ∃ a : Fin r → ℕ, (∀ i, a i ≤ m) ∧ pack w a = x := by
  unfold Fits at hx
  induction r generalizing x with
  | zero =>
    rw [mask_zero,Nat.and_zero] at hx
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simpa [pack] using hx⟩
  | succ r ih =>
    rw [mask_succ hw] at hx
    have lo := congrArg (· % 2^w) hx
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm] at lo
    have h0 : x % 2^w ≤ m := by
      exact lo ▸ Nat.and_le_right
    have hi := congrArg (· / 2^w) hx
    rw [Nat.and_div_two_pow,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hm,
      zero_add] at hi
    obtain ⟨a,ha,e⟩ := ih hi
    refine ⟨Fin.cons (x%2^w) a,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => simpa using ha j
    · rw [pack_cons]
      simp only [Fin.cons_zero,Fin.cons_succ,e,Nat.mod_add_div]

theorem unique {a b : Fin r → ℕ} (ha : ∀ i, a i < 2^w) (hb : ∀ i, b i < 2^w)
    (h : pack w a = pack w b) : a = b := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    rw [pack_cons,pack_cons] at h
    have e := congrArg (· % 2^w) h
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (ha 0),Nat.mod_eq_of_lt (hb 0)] at e
    rw [e] at h
    have eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^w) (Nat.add_left_cancel h)
    have tail := ih (fun i => ha i.succ) (fun i => hb i.succ) eq
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact congrFun tail i

end TasakaFour.Packed
