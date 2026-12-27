import FourRules

/-!
# The global contraction

A pointer in the table must refer to a direct estimate. Thus the use
of permutations cannot create a cycle. The proof works for an arbitrary
homogeneous degree. The finite hypothesis on the angular table is
discharged in FourCells.lean, separately from these analytic arguments.
-/
namespace TasakaFour.Finite
noncomputable section
open Finset
variable {n : ℕ} {r : Rows n} {M t : ℝ} {i j k l : ℕ} {x y z d : ℂ}

theorem certificate_at (hc : Finite.all = true)
    (hj : j < 60) (hk : k < 60) (hl : l < 60) : check j k l = true :=
  forallN_spec (forallN_spec (forallN_spec (p:=block) (n:=60) hc hj)
    (p:=row j) (n:=60) hk) (p:=check j k) (n:=60) hl

theorem Cell.origin (hx : Cell t i x) : Cell (t+i) 0 x := by
  have g := hx.rebase hx.lt
  rw [show rel i i = 0 by unfold rel; omega] at g
  exact g

theorem Envelope.referenced (e : Envelope r M) (h : 0 < M)
    (eq : Equations (edge r)) (hc : Finite.all = true)
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    {H : ℕ} (s : refOK i j k l H = true) :
    ‖edge r x y z d‖ ≤ M*q^(H+1) := by
  simp only [refOK,Bool.and_eq_true,decide_eq_true_eq] at s
  have c := certificate_at hc (rel_lt i j) (rel_lt i k) (rel_lt i l)
  have u := e.direct h eq hx.origin (hy.rebase hx.lt) (hz.rebase hx.lt)
    (hd.rebase hx.lt) c s.1
  exact u.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one q_pos.le q_lt.le (Nat.succ_le_succ s.2)) h.le)

private theorem indirect {j k l : ℕ} (v : check j k l = true) (s : 8 ≤ rule j k l) :
    refOK 0 j l k (height j k l) = true ∨
    refOK j 0 k l (height j k l) = true ∨
    refOK j 0 l k (height j k l) = true := by
  unfold check at v
  dsimp only at v
  simp only [beq_iff_eq] at v
  rw [ite_eq_right (show rule j k l ≠ 0 by omega)] at v
  rw [ite_eq_right (show rule j k l ≠ 1 by omega)] at v
  rw [ite_eq_right (show rule j k l ≠ 2 by omega)] at v
  rw [ite_eq_right (show rule j k l ≠ 3 by omega)] at v
  rw [ite_eq_right (show rule j k l ≠ 4 by omega)] at v
  rw [ite_eq_right (show rule j k l ≠ 5 by omega)] at v
  rw [ite_eq_right (show rule j k l ≠ 6 by omega)] at v
  rw [ite_eq_right (show rule j k l ≠ 7 by omega)] at v
  split at v
  · exact Or.inl v
  split at v
  · exact Or.inr (Or.inl v)
  exact Or.inr (Or.inr v)

theorem Envelope.improve (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hc : Finite.all = true)
    (hx : Cell t 0 x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d) :
    ‖edge r x y z d‖ ≤ M*q^(height j k l + 1) := by
  have v := certificate_at hc hy.lt hz.lt hd.lt
  rcases lt_or_ge (rule j k l) 8 with a|a
  · exact e.direct h eq hx hy hz hd v a
  rcases indirect v a with g|g|g
  · rw [eq.sym]
    exact e.referenced h eq hc hx hy hd hz g
  · rw [eq.norm_swap]
    exact e.referenced h eq hc hy hx hz hd g
  · rw [eq.sym,eq.norm_swap]
    exact e.referenced h eq hc hy hx hd hz g

theorem Envelope.contract (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hc : Finite.all = true) : Envelope r (M*q) := by
  intro t i j k l x y z d hx hy hz hd
  have u := e.improve h eq hc hx.origin (hy.rebase hx.lt) (hz.rebase hx.lt) (hd.rebase hx.lt)
  rw [wt,mul_assoc,mul_comm q,← pow_succ]
  exact u

theorem initial_envelope (r : Rows n) : ∃ M : ℝ, 0 < M ∧ Envelope r M := by
  let S : ℝ := ∑ v, ‖(r v : ℂ)‖
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have p := q_pos
  let M := (S+1)/q^4096
  have hM : 0 < M := div_pos (by linarith) (pow_pos p _)
  refine ⟨M,hM,?_⟩
  intro t i j k l x y z d hx hy hz hd
  have h : ‖edge r x y z d‖ ≤ S := by
    unfold edge form
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro v _
    simp only [BrownThree.powE,norm_mul,norm_pow,hx.norm,hy.norm,hz.norm,hd.norm,one_pow,mul_one]
    exact le_rfl
  have e : M*q^4096 = S+1 := div_mul_cancel₀ _ (pow_pos p _).ne'
  refine le_trans (b:=M*q^4096) (by rw [e]; linarith only [h]) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le q_lt.le (wt_le i j k l)) hM.le

theorem vanish (hc : Finite.all = true) (eq : Equations (edge r)) :
    ∀ x y z w, edge r x y z w = 0 := by
  obtain ⟨M,hM,h⟩ := initial_envelope r
  have p (k : ℕ) : 0 < M*q^k := mul_pos hM (pow_pos q_pos _)
  have iter (k : ℕ) : Envelope r (M*q^k) := by
    induction k with
    | zero => simpa only [pow_zero,mul_one] using h
    | succ k ih => rw [pow_succ,← mul_assoc]; exact ih.contract (p k) eq hc
  apply edge_unit_ext
  intro x y z w hx hy hz hw
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hp hM) q_lt
  have le := (iter k).major (p k) x y z w hx.le hy.le hz.le hw.le
  simp only [hx,hy,hz,hw,one_pow,one_mul] at le
  exact (not_lt_of_ge le) (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hk)

theorem injective_of_certificate (hc : Finite.all = true)
    (n : ℕ) {p : Rows n} (hp : Front p) (hk : (Z n - 1).vecMulLinear p = 0) : p = 0 :=
  reduce_to_edges (fun _ h => vanish hc h) hp hk

#print axioms TasakaFour.Finite.injective_of_certificate

end
end TasakaFour.Finite
