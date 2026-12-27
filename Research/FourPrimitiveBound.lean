import FourSparsePrimitive

/-! # Bounds on packed products -/
namespace TasakaFour.Packed
open Finset
variable {n : ℕ}

def grow (p n k t : ℕ) := t + k*((n+1)*(p*t))
def lieBound (p n m : ℕ) := 4*p*grow p n 1 (grow p n 2 (grow p n 3 m))

private theorem bits {p : ℕ} (hp : 0 < p) (a b t : ℕ) (h : a+b ≤ n) :
    sumUp (fun i => betaMod p a i (a+b-i) * t) (a+b+1) ≤ (n+1)*(p*t) := by
  rw [sumUp_range]
  apply le_trans (b := ∑ _i ∈ range (a+b+1), p*t)
  · exact sum_le_sum fun i _ => Nat.mul_le_mul_right t (Nat.mod_lt _ hp).le
  · simpa using Nat.mul_le_mul_right (p*t) (Nat.add_le_add_right h 1)

private theorem scale (M : Matrix (Quad n) (Quad n) ℕ) (v : Quad n → ℕ) (x y : ℕ)
    (a : ∀ i, v i ≤ x) (b : ∀ i, ∑ j, M i j * x ≤ y) (i : Quad n) :
    M.mulVec v i ≤ y :=
  le_trans (sum_le_sum fun j _ => Nat.mul_le_mul_left (M i j) (a j)) (b i)

private theorem constZ {p : ℕ} (hp : 0 < p) (t : ℕ) (i : Quad n) :
    ∑ j, natZ p i j * t ≤ grow p n 3 t := by
  have := i.total
  change ∑ j, natZ p i j * tab (fun _ _ _ => t) j ≤ _
  rw [row_eq,rowValue,grow]
  have e := bits (n:=n) hp i.a i.b t (by omega)
  have f := bits (n:=n) hp i.a i.c t (by omega)
  have g := bits (n:=n) hp i.a i.d t (by omega)
  omega

private theorem constY {p : ℕ} (hp : 0 < p) (t : ℕ) (i : Quad n) :
    ∑ j, natY p n i j * t ≤ grow p n 2 t := by
  have := i.total
  change ∑ j, natY p n i j * tab (fun _ _ _ => t) j ≤ _
  rw [yValue_eq,valueY,grow]
  have f := bits (n:=n) hp i.b i.c t (by omega)
  have g := bits (n:=n) hp i.b i.d t (by omega)
  omega

private theorem constX {p : ℕ} (hp : 0 < p) (t : ℕ) (i : Quad n) :
    ∑ j, natX p n i j * t ≤ grow p n 1 t := by
  have := i.total
  change ∑ j, natX p n i j * tab (fun _ _ _ => t) j ≤ _
  rw [xValue_eq,valueX,grow,one_mul]
  exact Nat.add_le_add_left (bits hp i.c i.d t (by omega)) _

private theorem constD {p : ℕ} (hp : 0 < p) (t : ℕ) (i : Quad n) :
    ∑ j, natD p n i j * t ≤ 4*p*t := by
  change ∑ j, natD p n i j * tab (fun _ _ _ => t) j ≤ _
  rw [dValue_eq,valueD]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
  exact le_of_eq (by ring)

theorem natLie_bound {w p m : ℕ} (hp : 0 < p) (hb : lieBound p n m < 2^w)
    (u : Quad n) : ∑ j, natLie p n u j * m < 2^w := by
  apply lt_of_le_of_lt _ hb
  change (natLie p n).mulVec (fun _ => m) u ≤ _
  rw [natLie,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have h : ∀ i : Quad n, (Matrix.of (natZ p)).mulVec (fun _ => m) i ≤ grow p n 3 m :=
    constZ hp m
  exact scale _ _ _ _ (scale _ _ _ _ (scale _ _ _ _ h (constY hp _)) (constX hp _))
    (constD hp _) u

end TasakaFour.Packed
