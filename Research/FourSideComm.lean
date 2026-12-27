import FourSideCap

/-!
# The last commutator cannot extend two levels beyond the side difference

Only the two highest instances of the triangular equation are
needed to eliminate a level by the period measurements.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
variable {l t : ℕ}

theorem comm_skew (q : Rows n) (D i j k : ℕ) :
    commFace q D i j k = -commFace q D j i k := by
  unfold commFace frontComm
  ring

theorem comm_jac (q : Rows n) (D i j k : ℕ) :
    commFace q D i j k + commFace q D j k i + commFace q D k i j = 0 := by
  unfold commFace frontComm
  ring

theorem comm_wt (q : Rows n) (D i j k : ℕ) (ne : commFace q D i j k ≠ 0) :
    i+j+k+D=n := by
  by_contra h
  apply ne
  rw [commFace,frontComm,off_weight _ _ _ _ _ h,off_weight _ j i k D (by omega),
    off_weight _ k i j D (by omega),off_weight _ k j i D (by omega)]
  ring

theorem side_skew (q : Rows n) (D i j b : ℕ) :
    sideDiff q D i j b = -sideDiff q D j i b := by unfold sideDiff; ring

section
variable (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
include hz p

theorem side_move (a x y : ℕ) :
    sideDiff q D x y a =
    lowerSum (level (commFace q D) y) a x - lowerSum (level (commFace q D) x) a y := by
  rw [sideDiff,last_compare hz p]
  simp only [lowerSum,level,commFace,mul_sub,sum_sub_distrib]

theorem side_from_comm (c : capped t (commFace q D)) : capped t (sideDiff q D) := by
  have z (i j k : ℕ) (h : t < k) : commFace q D i j k = 0 := by
    have e := comm_jac q D i j k
    rwa [c j k i (by omega),c k i j (by omega),add_zero,add_zero] at e
  have v (x y a : ℕ) (h : t < y) : sideDiff q D x y a = 0 := by
    rw [side_move hz p,lowerSum,lowerSum,← sum_sub_distrib]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [level,level,z _ _ _ h,c i _ x (by omega),mul_zero,sub_zero]
  intro i j a h
  rcases h with h|h
  · rw [side_skew,v _ _ _ h,neg_zero]
  exact v _ _ _ h

theorem comm_edge_formula (c : capped (t+1) (commFace q D)) (i j : ℕ) :
    sideDiff q D j t (i+1) =
    lowerSum (level (commFace q D) t) (i+1) j -
      bin (i+1) i * commFace q D i (t+1) j := by
  rw [side_move hz p,lowerSum,lowerSum,sum_range_succ (f:=fun u =>
    bin (i+1) u * level (commFace q D) j u (i+1+t-u))]
  have z : (∑ u ∈ range i, bin (i+1) u * level (commFace q D) j u (i+1+t-u)) = 0 := by
    apply sum_eq_zero
    intro u hu
    have := mem_range.mp hu
    rw [level,c _ _ _ (by omega),mul_zero]
  rw [z,zero_add,show i+1+t-i=t+1 by omega]
  rfl

theorem comm_level (c : capped t (commFace q D)) (i a : ℕ) :
    sideDiff q D i t a = lowerSum (level (commFace q D) t) a i := by
  rw [side_move hz p]
  have v : lowerSum (level (commFace q D) i) a t = 0 := by
    apply sum_eq_zero
    intro u hu
    have := mem_range.mp hu
    rw [level,c _ _ _ (by omega),mul_zero]
  rw [v,sub_zero]

theorem comm_last_of_short (c : capped t (commFace q D))
    (e : capped l (sideDiff q D)) (lt : l < t) (i j : ℕ) :
    commFace q D i j t = 0 := by
  have z (a b : ℕ) : lowerSum (level (commFace q D) t) a b = 0 := by
    rw [← comm_level hz p c,e b t a (Or.inr lt)]
  have sk : ∀ a b, level (commFace q D) t a b = -level (commFace q D) t b a :=
    fun a b => comm_skew q D a b t
  have h := jump_detect (halves (level (commFace q D) t)) (i+j) (fun a b _ => by
    rw [halves_jump sk,z,neg_zero]) i j rfl
  exact (halves_eq sk i j).symm.trans (sub_eq_zero.mpr h)

theorem comm_high_sym (c : capped t (commFace q D))
    (e : capped l (sideDiff q D)) (lt : l < t) (i j : ℕ) :
    commFace q D i t j = commFace q D j t i := by
  have w := comm_jac q D i t j
  rw [comm_last_of_short hz p c e lt,comm_skew q D t j] at w
  linear_combination w

theorem comm_peel (c : capped (t+1) (commFace q D))
    (e : capped l (sideDiff q D)) (lt : l < t)
    (td : t<D) (z : PanelsZero q D) : capped t (commFace q D) := by
  let f := level (commFace q D) t
  have sk : ∀ a b, f a b = -f b a := fun a b => comm_skew q D a b t
  have v (i j : ℕ) : lowerSum f (i+1) j = bin (i+1) i * commFace q D i (t+1) j := by
    have h := comm_edge_formula hz p c i j
    rw [e j t _ (by omega)] at h
    exact sub_eq_zero.mp h.symm
  have scale (i j : ℕ) : bin (i+1) i * lowerSum f (j+1) i =
      bin (j+1) j * lowerSum f (i+1) j := by
    rw [v,v,comm_high_sym hz p c e (by omega) j i]
    ring
  have off (i j : ℕ) : f i j = 0 := by
    by_contra ne
    obtain ⟨x,y,u,a,b⟩ := quarter_detect (f:=f) (r:=i+j) sk scale ⟨i,j,rfl,ne⟩
    have w := comm_wt q D x y t b
    have h : y ≤ t+1 := le_of_not_gt (fun g => b (c _ _ _ (Or.inr g)))
    exact b (stamp_zero (f:=f) sk scale (z (i+j) t (by omega) (by omega) (by omega) td) x y u)
  have vanish (i j : ℕ) : commFace q D i (t+1) j = 0 := by
    have h := v i j
    simp only [lowerSum,off,mul_zero,sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (adjacent_ne i)
  intro i j k h
  by_cases bad : t+1 < i ∨ t+1 < j
  · exact c _ _ _ bad
  rcases (show i=t+1 ∨ j=t+1 by omega) with rfl|rfl
  · rw [comm_skew,vanish,neg_zero]
  exact vanish _ _

theorem comm_cap (hb : Box n D (values q)) (e : capped l (sideDiff q D))
    (z : PanelsZero q D) : capped (l+1) (commFace q D) := by
  have init : capped D (commFace q D) := by
    intro i j k h
    have v (x y t : ℕ) (bad : D < x ∨ D < y ∨ D < t) : values q x y t D = 0 := by
      by_contra ne
      have := hb x y t D ne
      omega
    rw [commFace,frontComm,v i _ _ (by omega),v j _ _ (by omega),
      v k _ _ (by omega),v k _ _ (by omega)]
    ring
  have down (r : ℕ) : capped (D-r) (commFace q D) ∨ D-r ≤ l := by
    induction r with
    | zero =>
      left
      rw [Nat.sub_zero]
      exact init
    | succ r ih =>
      by_cases h : D-(r+1) ≤ l
      · exact Or.inr h
      have c := ih.resolve_right (by omega)
      rw [show D-r=D-(r+1)+1 by omega] at c
      exact Or.inl (comm_peel hz p c e (by omega) (by omega) z)
  by_cases h : D≤l+1
  · exact fun i j k bad => init i j k (by omega)
  have c := (down (D-(l+1))).resolve_right (by omega)
  rwa [show D-(D-(l+1))=l+1 by omega] at c
end

#print axioms TasakaFour.Column.Recovery.side_from_comm
#print axioms TasakaFour.Column.Recovery.comm_cap


end
end TasakaFour.Column.Recovery
