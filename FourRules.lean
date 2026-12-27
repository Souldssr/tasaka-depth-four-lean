import FourLines

/-! # Soundness of the individual choices in the finite verifier -/
namespace TasakaFour.Finite
noncomputable section
variable {n : ℕ} {r : Rows n} {M t : ℝ} {i j k l s : ℕ} {x y z d : ℂ}

theorem zone_pos (hx : Cell t i x) {e : ℕ} (g : zone s i e = true) :
    ∃ u, Window (t+s) u ∧ x^2 = turn (u+e)^2 := by
  obtain ⟨a,ha,ex⟩ := hx.pos
  simp only [zone,Bool.or_eq_true,beq_iff_eq] at g
  rcases g with g|g
  · refine ⟨t+s+a,⟨by linarith [ha.1],by linarith [ha.2]⟩,?_⟩
    rw [ex,g,turn_mod,Nat.cast_add,show t+((s:ℝ)+e)+a=t+s+a+e by ring]
  · refine ⟨t+s+1+a,⟨by linarith [ha.1],by linarith [ha.2]⟩,?_⟩
    rw [ex,g,turn_mod,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      show t+((s:ℝ)+e+1)+a=t+s+1+a+e by ring]

private theorem six_at (eq : Equations (edge r)) (m : Major (edge r) M)
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    (g : fitsAt s i j k l = true) :
    Six (edge r) (3*M/5) x y z d := by
  simp only [fitsAt,Bool.and_eq_true] at g
  obtain ⟨a,ha,ea⟩ := zone_pos hx g.1.1.1
  obtain ⟨b,hb,eb⟩ := zone_pos hy g.1.1.2
  obtain ⟨c,hc,ec⟩ := zone_pos hz g.1.2
  obtain ⟨u,hu,eu⟩ := zone_pos hd g.2
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,add_zero] at ea eb ec eu
  unfold Six
  rw [edge_congr r ea eb ec eu,edge_congr r ea ec eb eu,edge_congr r ea eu eb ec,
    edge_congr r eb ec ea eu,edge_congr r eb eu ea ec,edge_congr r ec eu ea eb]
  exact (turn_cluster ha hb hc hu).bound eq m

private theorem six_fit (eq : Equations (edge r)) (m : Major (edge r) M)
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    (g : fits i j k l = true) :
    Six (edge r) (3*M/5) x y z d := by
  rw [fits,Bool.or_eq_true] at g
  rcases g with g | g <;> exact six_at eq m hx hy hz hd g

private theorem leg_bound (eq : Equations (edge r)) (m : Major (edge r) M)
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    (g : leg i j k l = true) : ‖edge r x y z d‖ ≤ 3*M/5 := by
  simp only [leg,Bool.or_eq_true] at g
  rcases g with ((g|g)|g)|g
  · exact (six_fit eq m hx hy hz hd g).1
  · exact (six_fit eq m hx hz hy hd g).2.1
  · exact (six_fit eq m hx hz hd hy g).2.2.1
  · exact (six_fit eq m hz hd hx hy g).2.2.2.2.2

theorem cluster_bound (eq : Equations (edge r)) (m : Major (edge r) M)
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    (g : clustered i j k l = true) : ‖edge r x y z d‖ ≤ 3*M/5 := by
  simp only [clustered,Bool.or_eq_true] at g
  rcases g with ((g|g)|g)|g
  · exact leg_bound eq m hx hy hz hd g
  · rw [eq.norm_swap]
    exact leg_bound eq m hy hx hz hd g
  · rw [eq.sym]
    exact leg_bound eq m hx hy hd hz g
  · rw [eq.sym,eq.norm_swap]
    exact leg_bound eq m hy hx hd hz g

theorem Envelope.div (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d) :
    ‖edge r x y z d‖ ≤ price M (divCost i j k l) := by
  have g := eq.norm_div x y z d
  rw [eq.sym x d y z] at g
  rw [divCost,price_add]
  exact g.trans (add_le_add (e.basic h hx hz hy hd) (e.basic h hx hd hz hy))

theorem Envelope.tri (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hx : Cell t 0 x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    {T : ℕ} (g : triOK j k l T = true) :
    ‖edge r x y z d‖ ≤ price M T := by
  simp only [triOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  rcases link_triangle hx hy hz g.1.1.1 with a|a|a
  · exact (e.pair h eq hx hy hz hd a).trans (price_mono h g.1.1.2)
  · refine le_trans ?_ (price_mono h g.1.2)
    rw [price_add]
    have b := eq.norm_div x y z d
    rw [eq.sym x d y z] at b
    exact b.trans (add_le_add (e.pair h eq hx hz hy hd a) (e.basic h hx hd hz hy))
  · refine le_trans ?_ (price_mono h g.2)
    rw [price_add,eq.norm_swap]
    have b := eq.norm_div y x z d
    rw [eq.sym y d x z] at b
    exact b.trans (add_le_add (e.pair h eq hy hz hx hd a) (e.basic h hy hd hz hx))

theorem Envelope.matching (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    {T : ℕ} (g : crossOK i j k l T = true) :
    ‖edge r x y z d‖ ≤ price M T := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq] at g
  exact (e.cross h eq hx hy hz hd (link_of_safe hx hz g.1.1)
    (link_of_safe hy hd g.1.2)).trans (price_mono h g.2)

private theorem small_price {T : ℕ} (h : 0 < M) (b : 3*unit ≤ 5*T) :
    3*M/5 ≤ price M T := by
  have a : (3:ℝ)*unit ≤ 5*T := by exact_mod_cast b
  rw [price, div_mul_eq_mul_div, le_div_iff₀ unit_pos]
  linarith only [mul_le_mul_of_nonneg_left a h.le]

/-- The part of the integer test that uses a direct analytic bound. -/
theorem Envelope.direct (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hx : Cell t 0 x) (hy : Cell t j y) (hz : Cell t k z) (hd : Cell t l d)
    (g : check j k l = true) (a : rule j k l < 8) :
    ‖edge r x y z d‖ ≤ M*q^(height j k l + 1) := by
  refine le_trans ?_ (lo_le h _)
  unfold check at g
  dsimp only at g
  simp only [beq_iff_eq] at g
  split at g
  · exact (e.div h eq hx hy hz hd).trans (price_mono h (of_decide_eq_true g))
  split at g
  · rw [eq.norm_swap]
    exact (e.div h eq hy hx hz hd).trans (price_mono h (of_decide_eq_true g))
  split at g
  · rw [Bool.and_eq_true] at g
    obtain ⟨s,b⟩ := g
    exact (cluster_bound eq (e.major h) hx hy hz hd s).trans (small_price h (of_decide_eq_true b))
  split at g
  · rw [Bool.and_eq_true] at g
    obtain ⟨s,b⟩ := g
    exact (e.pair h eq hx hy hz hd (link_of_safe hx hy s)).trans
      (price_mono h (of_decide_eq_true b))
  split at g
  · exact e.matching h eq hx hy hz hd g
  split at g
  · rw [eq.sym]
    exact e.matching h eq hx hy hd hz g
  split at g
  · exact e.tri h eq hx hy hz hd g
  split at g
  · rw [eq.sym]
    exact e.tri h eq hx hy hd hz g
  omega

end
end TasakaFour.Finite
