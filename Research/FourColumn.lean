import FourRank
import FourEnds

/-!
# Moving a column equation past a maximal index

For fixed prefix coordinates, a column in the right kernel obeys a
lower-depth kernel equation when the moving index passes an entry at
least as large as both entries in the corresponding output pair.
-/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
variable {n : ℕ}

def Vanishes (M : Matrix (Quad n) (Quad n) ℚ) (q : Rows n) : Prop :=
  ∀ u, ∑ v, M u v * q v = 0

theorem vanishes_iff {M : Matrix (Quad n) (Quad n) ℚ} {q : Rows n} :
    Vanishes M q ↔ M.mulVecLin q = 0 :=
  ⟨fun h => funext h, fun h u => congrFun h u⟩

private theorem crossing (a b x y : ℕ) (t : a + b = x + y) (hx : x ≤ b) (hy : y ≤ b) :
    (if a = x then 1 else 0) + beta a x y = (if b = x then 1 else 0) := by
  have h (j : ℕ) (hj : a ≤ j) :
      ((2 * (a+1)).choose (2 * (j+1)) : ℚ) = if a = j then 1 else 0 := by
    by_cases e : a = j
    · simp [e]
    · rw [Nat.choose_eq_zero_of_lt (by omega),ite_eq_right e,Nat.cast_zero]
  unfold beta
  simp only [h x (by omega),h y (by omega),show a = y ↔ b = x by omega]
  ring

private theorem eqY (u v : Quad n)
    (le : v.c = u.c → v.d = u.d → v.a ≤ u.b ∧ v.b ≤ u.b) :
    Z n u v = Y n (flip n u) v := by
  have := u.total
  have := v.total
  have e : u = v ↔ u.a = v.a ∧ v.c = u.c ∧ v.d = u.d := by
    constructor
    · rintro rfl; simp
    · intro h; apply Quad.ext <;> omega
  have f : flip n u = v ↔ u.b = v.a ∧ v.c = u.c ∧ v.d = u.d := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · intro h; apply Quad.ext <;> dsimp [flip] <;> omega
  simp only [Z,Y,Matrix.of_apply,e,f]
  dsimp [flip]
  by_cases hc : v.c = u.c
  · by_cases hd : v.d = u.d
    · obtain ⟨hx,hy⟩ := le hc hd
      simp only [hc,hd,and_true,ite_true]
      rw [crossing u.a u.b v.a v.b (by omega) hx hy]
    · simp [hd]
      rfl
  · simp [hc]
    rfl

private theorem eqX (u v : Quad n)
    (le : v.a = u.b → v.d = u.d → v.b ≤ u.c ∧ v.c ≤ u.c) :
    Y n (flip n u) v = X n (push3 n u) v := by
  have := u.total
  have := v.total
  have e : flip n u = v ↔ u.a = v.b ∧ v.a = u.b ∧ v.d = u.d := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · intro h; apply Quad.ext <;> dsimp [flip] <;> omega
  have f : push3 n u = v ↔ u.c = v.b ∧ v.a = u.b ∧ v.d = u.d := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · intro h; apply Quad.ext <;> dsimp [push3] <;> omega
  simp only [X,Y,Matrix.of_apply,e,f]
  dsimp [flip,push3]
  by_cases ha : v.a = u.b
  · by_cases hd : v.d = u.d
    · obtain ⟨hx,hy⟩ := le ha hd
      simp only [ha,hd,and_true,ite_true]
      rw [crossing u.a u.c v.b v.c (by omega) hx hy]
    · simp [hd]
      rfl
  · simp [ha]

private theorem eqId (u v : Quad n)
    (le : v.c ≤ u.d ∧ v.d ≤ u.d) :
    X n (push3 n u) v = if push4 n u = v then 1 else 0 := by
  have := u.total
  have := v.total
  have e : push3 n u = v ↔ u.a = v.c ∧ v.a = u.b ∧ v.b = u.c := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · intro h; apply Quad.ext <;> dsimp [push3] <;> omega
  have f : push4 n u = v ↔ u.d = v.c ∧ v.a = u.b ∧ v.b = u.c := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · intro h; apply Quad.ext <;> dsimp [push4] <;> omega
  simp only [X,Matrix.of_apply,e,f]
  dsimp [push3]
  by_cases ha : v.a = u.b
  · by_cases hb : v.b = u.c
    · simp only [ha,hb,and_true,ite_true]
      exact crossing u.a u.d v.c v.d (by omega) le.1 le.2
    · simp [hb]
  · simp [ha]

variable {q : Rows n}

/-- Fixing the maximal entry in the first slot leaves a depth-three equation. -/
theorem at_first (hz : Vanishes (Z n) q) (u : Quad n)
    (he : ∀ v, q v ≠ 0 → v.a ≤ u.a ∧ v.b ≤ u.a) :
    ∑ v, Y n u v * q v = 0 := by
  rw [← hz (flip n u)]
  apply sum_congr rfl
  intro v _
  by_cases e : q v = 0
  · simp [e]
  · rw [eqY _ v (fun _ _ => he v e)]
    rfl

/-- If the maximum is attained in slot two but not slot three,
the last pair is in the right kernel of the two-letter matrix. -/
theorem at_second (hz : Vanishes (Z n) q) (u : Quad n)
    (he : ∀ v, q v ≠ 0 → v.b ≤ u.b ∧ v.c < u.b) :
    ∑ v, X n u v * q v = 0 := by
  let w := (push3 n).symm u
  rw [← hz w]
  apply sum_congr rfl
  intro v _
  by_cases e : q v = 0
  · simp [e]
  · obtain ⟨hb,hc⟩ := he v e
    rw [eqY w v (fun h _ => ((ne_of_lt hc) h).elim),
      eqX w v (fun _ _ => ⟨hb,hc.le⟩)]
    rfl

theorem at_third (hz : Vanishes (Z n) q) (u : Quad n)
    (he : ∀ v, q v ≠ 0 → v.c ≤ u.c ∧ v.d < u.c) : q u = 0 := by
  let w := (push4 n).symm u
  have h : ∑ v, (if u = v then (1:ℚ) else 0) * q v = 0 := by
    refine Eq.trans ?_ (hz w)
    apply sum_congr rfl
    intro v _
    by_cases e : q v = 0
    · simp [e]
    · obtain ⟨hc,hd⟩ := he v e
      rw [eqY w v (fun _ h => ((ne_of_lt hd) h).elim),
        eqX w v (fun _ h => ((ne_of_lt hd) h).elim),
        eqId w v ⟨hc,hd.le⟩]
      rfl
  simpa [ite_mul] using h

theorem bound_c (hz : Vanishes (Z n) q) (m : ℕ)
    (hd : ∀ v, q v ≠ 0 → v.d ≤ m) : ∀ v, q v ≠ 0 → v.c ≤ m := by
  classical
  intro v hv
  let s := univ.filter fun w => q w ≠ 0
  have vh : v ∈ s := mem_filter.mpr ⟨mem_univ _,hv⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image s Quad.c ⟨v,vh⟩
  by_contra! h
  apply (mem_filter.mp hu).2
  apply at_third hz u
  intro w hw
  exact ⟨hm w (mem_filter.mpr ⟨mem_univ _,hw⟩),lt_of_le_of_lt (hd w hw)
    (lt_of_lt_of_le h (hm v vh))⟩

#print axioms TasakaFour.Column.bound_c
end
end TasakaFour.Column
