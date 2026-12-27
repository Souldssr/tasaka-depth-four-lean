import FourAverage

/-!
# Relative indices on the projective unit circle

The sectors are closed and arbitrary signs of representatives are
allowed. A link contains representatives whose difference can be
estimated using either endpoint as the origin of the angular grid.
-/
namespace TasakaFour
noncomputable section
open scoped Real
namespace Finite
variable {i j k l : ℕ} {t a b : ℝ} {x y z w : ℂ}

structure Cell (t : ℝ) (i : ℕ) (x : ℂ) : Prop where
  lt : i < 60
  pos : ∃ a, Within a ∧ x^2 = turn (t+i+a)^2

theorem norm_of_sq {x y : ℂ} (h : x^2 = y^2) : ‖x‖ = ‖y‖ := by
  have e := congrArg norm h
  simp only [norm_pow] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem Cell.norm (h : Cell t i x) : ‖x‖ = 1 := by
  obtain ⟨a,_,e⟩ := h.pos
  rw [norm_of_sq e,turn_norm]

theorem Cell.disk (h : Cell t i x) : InDisk x := h.norm.le

theorem rel_lt (i j : ℕ) : rel i j < 60 := Nat.mod_lt _ (by decide)

theorem turn_mod (t : ℝ) (k : ℕ) (a : ℝ) :
    turn (t+((k%60:ℕ):ℝ)+a)^2 = turn (t+k+a)^2 := by
  have h (u : ℝ) (n : ℕ) : turn (u+60*n)^2 = turn u^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,show u+60*((n:ℝ)+1)=u+60*n+60 by ring,turn_add_60,neg_sq,ih]
  have r : ((k%60:ℕ):ℝ)+60*((k/60:ℕ):ℝ) = k := by exact_mod_cast Nat.mod_add_div k 60
  rw [show t+(k:ℝ)+a = (t+((k%60:ℕ):ℝ)+a)+60*((k/60:ℕ):ℝ) by linarith,h]

theorem Cell.cover {x : ℂ} (hx : ‖x‖ = 1) : ∃ i : ℕ, Cell 0 i x := by
  have h := step_pos
  let s := x.arg/step+120
  have hs : 0 ≤ s := by
    have e : -60 ≤ x.arg/step := by
      rw [le_div_iff₀ h]
      linarith only [step_mul,Complex.neg_pi_lt_arg x]
    unfold s
    linarith
  let k := ⌊s⌋₊
  have he : Within (s-k) :=
    ⟨sub_nonneg.mpr (Nat.floor_le hs),by
      have hl := Nat.lt_floor_add_one s
      unfold k
      linarith⟩
  refine ⟨k%60,Nat.mod_lt _ (by decide),s-k,he,?_⟩
  have e : turn (x.arg/step) = x := by
    rw [turn,mul_div_cancel₀ _ h.ne']
    simpa only [hx,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I x
  rw [turn_mod,show (0:ℝ)+k+(s-k)=s by ring,show s=x.arg/step+120 by rfl,
    turn_add_120,e]

theorem Cell.rebase (h : Cell t j x) (hi : i < 60) : Cell (t+i) (rel i j) x := by
  obtain ⟨a,ha,e⟩ := h.pos
  refine ⟨rel_lt _ _,a,ha,?_⟩
  have eq : i + (((j+60-i : ℕ):ℝ)) = (j:ℝ)+60 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [rel,turn_mod,e,show t+i+((j+60-i:ℕ):ℝ)+a = t+j+a+60 by linarith,
    turn_add_60,neg_sq]

theorem turn_cell (t : ℝ) (i m : ℕ) (ha : Within a) :
    Cell t (plus i m) (turn (t+i)*turn (m+a)) := by
  refine ⟨Nat.mod_lt _ (by decide),a,ha,?_⟩
  rw [plus,turn_mod,Nat.cast_add,← turn_add,show t+i+(m+a)=t+(i+m:ℝ)+a by ring]

theorem delta_sq (t : ℝ) (i j : ℕ) (hi : i < 60) (a : ℝ) :
    turn (t+i+delta (rel i j)+a)^2 = turn (t+j+a)^2 := by
  have e : turn (t+i+((rel i j):ℝ)+a)^2 = turn (t+j+a)^2 := by
    rw [rel,turn_mod,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat,
      show t+i+(j+60-i:ℝ)+a = t+j+a+60 by ring,turn_add_60,neg_sq]
  unfold delta
  split
  · exact e
  · rw [show t+i+((rel i j:ℝ)-60)+a = t+i+rel i j+a-60 by ring,turn_sub_60,neg_sq,e]

private theorem delta_rev (hi : i < 60) (hj : j < 60) (hg : dist (rel i j) ≤ 20) :
    delta (rel j i) = -delta (rel i j) := by
  unfold dist rel at hg
  unfold delta rel
  split <;> split
  all_goals
    have e : ((i+60-j)%60)+((j+60-i)%60) = 60 ∨
        ((i+60-j)%60) = 0 ∧ ((j+60-i)%60) = 0 := by omega
    first
    | exfalso; omega
    | rw [show (i+60-j)%60=0 by omega,show (j+60-i)%60=0 by omega]; norm_num
    | have e' : (((i+60-j)%60:ℕ):ℝ)+(((j+60-i)%60:ℕ):ℝ)=60 := by
        exact_mod_cast (show ((i+60-j)%60)+((j+60-i)%60) = 60 by omega)
      linarith only [e']

/-- The short representative with the first endpoint held fixed. -/
def Reach (t : ℝ) (i j : ℕ) (u : ℂ) : Prop :=
  dist (rel i j) ≤ 20 ∧ ∃ a b, Within a ∧ Within b ∧ |a-(delta (rel i j)+b)| ≤ 20 ∧
    u^2 = (turn (t+i)*(turn a-turn (delta (rel i j)+b)))^2

theorem Reach.radius {u : ℂ} (h : Reach t i j u) :
    ‖u‖^2 ≤ q^(radiusExponent (rel i j)) := by
  obtain ⟨g,a,b,ha,hb,hd,he⟩ := h
  rw [norm_of_sq he,norm_mul,turn_norm,one_mul]
  exact (radius_of_chord (rel_lt i j) g ha hb hd).le (rel_lt i j) g

theorem Reach.disk {u : ℂ} (h : Reach t i j u) : InDisk u :=
  inDisk_of_sq (h.radius.trans (q_le _))

def Link (t : ℝ) (i j : ℕ) (x y : ℂ) : Prop :=
  ∃ X Y : ℂ, X^2 = x^2 ∧ Y^2 = y^2 ∧ Reach t i j (X-Y) ∧ Reach t j i (X-Y)

theorem link_of_pos (hi : i < 60) (hj : j < 60)
    (hg : dist (rel i j) ≤ 20) (ha : Within a) (hb : Within b)
    (hx : x^2 = turn (t+i+a)^2) (hy : y^2 = turn (t+j+b)^2)
    (hd : |a-(delta (rel i j)+b)| ≤ 20) : Link t i j x y := by
  let k := delta (rel i j)
  have rev := delta_rev hi hj hg
  refine ⟨turn (t+i+a),turn (t+i+k+b),hx.symm,
    (delta_sq t i j hi b).trans hy.symm,⟨hg,a,b,ha,hb,hd,?_⟩,?_,b,a,hb,ha,?_,?_⟩
  · rw [mul_sub,← turn_add,← turn_add,← add_assoc]
  · rw [← Nat.cast_le (α:=ℝ),← delta_abs (rel_lt j i),rev,abs_neg,delta_abs (rel_lt i j)]
    exact_mod_cast hg
  · rw [rev,show b-(-delta (rel i j)+a)= -(a-(delta (rel i j)+b)) by ring,abs_neg]
    exact hd
  · have e : turn (t+j)^2 = turn (t+i+k)^2 := by
      simpa only [add_zero] using (delta_sq t i j hi 0).symm
    rw [mul_pow,e,← mul_pow,rev,mul_sub,← turn_add,← turn_add,
      show t+i+k+(-delta (rel i j)+a)=t+i+a by unfold k; ring,← neg_sub,neg_sq]

theorem link_of_safe (hx : Cell t i x) (hy : Cell t j y) (s : safe i j = true) :
    Link t i j x y := by
  have e : dist (rel i j) < 20 := of_decide_eq_true s
  obtain ⟨a,ha,ex⟩ := hx.pos
  obtain ⟨b,hb,ey⟩ := hy.pos
  exact link_of_pos hx.lt hy.lt e.le ha hb ex ey
    ((abs_delta_shift (rel_lt _ _) ha hb).2.trans
      (by exact_mod_cast (show dist (rel i j)+1 ≤ 20 by omega)))

theorem link_triangle (hx : Cell t 0 x) (hy : Cell t j y) (hz : Cell t k z)
    (s : j = 20 ∧ k = 40 ∨ j = 40 ∧ k = 20) :
    Link t 0 j x y ∨ Link t 0 k x z ∨ Link t j k y z := by
  obtain ⟨a,ha,ex⟩ := hx.pos
  obtain ⟨b,hb,ey⟩ := hy.pos
  obtain ⟨c,hc,ez⟩ := hz.pos
  have p := ha.1
  have q' := ha.2
  have r := hb.1
  have s' := hb.2
  have u := hc.1
  have v := hc.2
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases h : b ≤ a
    · exact Or.inl (link_of_pos hx.lt hy.lt (by decide) ha hb ex ey (by
        norm_num [delta,rel,abs_le]; constructor <;> linarith))
    by_cases g : a ≤ c
    · exact Or.inr (Or.inl (link_of_pos hx.lt hz.lt (by decide) ha hc ex ez (by
        norm_num [delta,rel,abs_le]; constructor <;> linarith)))
    exact Or.inr (Or.inr (link_of_pos hy.lt hz.lt (by decide) hb hc ey ez (by
      norm_num [delta,rel,abs_le]; constructor <;> linarith)))
  · by_cases h : a ≤ b
    · exact Or.inl (link_of_pos hx.lt hy.lt (by decide) ha hb ex ey (by
        norm_num [delta,rel,abs_le]; constructor <;> linarith))
    by_cases g : c ≤ a
    · exact Or.inr (Or.inl (link_of_pos hx.lt hz.lt (by decide) ha hc ex ez (by
        norm_num [delta,rel,abs_le]; constructor <;> linarith)))
    exact Or.inr (Or.inr (link_of_pos hy.lt hz.lt (by decide) hb hc ey ez (by
      norm_num [delta,rel,abs_le]; constructor <;> linarith)))

end Finite
end
end TasakaFour
