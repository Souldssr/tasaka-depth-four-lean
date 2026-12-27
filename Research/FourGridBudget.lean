import FourFlagGrid

/-! # Charging the grid and the full flat subspace to disjoint slots -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}

def locate (n : ℕ) : Labels n ⊕ (Bool × Grid n) → Bool × Reserve n
  | .inl u => putFlag u
  | .inr (i,u) => (i,putGrid u)

theorem locate_inj (n : ℕ) : Function.Injective (locate n) := by
  have ne (u : Labels n) (b : Bool × Grid n) : locate n (.inl u) ≠ locate n (.inr b) := by
    intro e
    have w : putPair u = putGrid b.2 := congrArg Prod.snd e
    exact free_grid _ (w ▸ put_packed u)
  rintro (u|u) (v|v) h
  · exact congrArg Sum.inl (flag_inj h)
  · exact (ne u v h).elim
  · exact (ne v u h.symm).elim
  exact congrArg Sum.inr (Prod.ext (congrArg (fun p : Bool × Reserve n => p.1) h) (grid_inj (congrArg Prod.snd h)))

theorem grid_fits (n : ℕ) :
    finrank ℚ (flatSpace n) + Fintype.card (Grid n) ≤ Fintype.card (Reserve n) := by
  have w := Fintype.card_le_of_injective (locate n) (locate_inj n)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Labels,
    two_letters,equal_letters] at w
  have := flat_upper n
  omega

abbrev Readings (n : ℕ) := flatSpace n × (Grid n → ℚ)

theorem pack_exists (n : ℕ) :
    ∃ l : Readings n →ₗ[ℚ] (Reserve n → ℚ), Function.Injective l := by
  apply finrank_le_iff_exists_linearMap.mp
  unfold Readings
  rw [finrank_prod,finrank_pi,finrank_pi]
  exact grid_fits n

def write (l : Rows n →ₗ[ℚ] (Reserve n → ℚ)) : Module.End ℚ (Rows n) where
  toFun q u := if h : reserved u then l q ⟨u,h⟩ else read n q u
  map_add' q r := by
    funext u
    simp only [map_add,Pi.add_apply]
    split <;> rfl
  map_smul' c q := by
    funext u
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> rfl

def Written (l : Rows n →ₗ[ℚ] (Reserve n → ℚ)) (q : Rows n) : Prop :=
  ∀ u : Quad n, u.b < u.c → u.c < u.d → write l q u = 0

variable {l : Rows n →ₗ[ℚ] (Reserve n → ℚ)}

theorem Written.clear (p : Written l q) : l q = 0 := by
  funext u
  have v := p u.val u.property.1 u.property.2.1
  simp only [write,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left u.property] at v
  exact v

theorem Written.cross_order (p : Written l q) (a b c d : ℕ) (ab : a < b) (cd : c < d)
    (ac : a≤c) (pos : 0 < c) : cross (values q) a b c d = 0 := by
  have r (u : Quad n) (h : u.b < u.c) (t : u.c < u.d) (s : u.b≤u.a) (w : 0 < u.a) :
      read n q u = 0 := by
    have z := p u h t
    have g : ¬reserved u := by unfold reserved; omega
    simpa only [write,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right g] using z
  by_cases wt : a+b+c+d=n
  case neg => exact cross_off wt
  by_cases h : b < d
  · have e := r ⟨c,a,b,d,by omega⟩ ab h ac pos
    simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (by omega : ¬c < a),
      ite_eq_right (by omega : ¬d≤c),ite_eq_right pos.ne'] using e
  rcases ac.eq_or_lt with rfl|l
  · rcases lt_or_eq_of_le (not_lt.mp h) with lt|eq
    · rw [cross_swap]
      have e := r ⟨a,a,d,b,by omega⟩ cd lt le_rfl pos
      simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (lt_irrefl a),
        ite_eq_right (by omega : ¬b≤a),ite_eq_right pos.ne',neg_eq_zero] using e
    subst d
    exact neg_eq_self.mp (cross_swap (values q) a b a b).symm
  have e := r ⟨b,a,c,d,by omega⟩ l cd ab.le (by dsimp; omega)
  simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (by omega : ¬b < a),
    ite_eq_left (not_lt.mp h)] using e


theorem Written.pair (p : Written l q) (hz : Vanishes (Z n) q) : PairZero (values q) := by
  apply cross_complete hz
  intro a b i j h l
  have e (x y : ℕ) (t : x < y) : cross (values q) x y i j = 0 := by
    rcases le_total x i with c|c
    · exact p.cross_order _ _ _ _ t l c h
    rw [cross_swap,p.cross_order _ _ _ _ l t c (by omega),neg_zero]
  rcases lt_trichotomy a b with t|t|t
  · exact e a b t
  · subst b
    exact neg_eq_self.mp (cross_first (values q) a a i j).symm
  rw [cross_first,e _ _ t,neg_zero]


#print axioms TasakaFour.Column.Curvature.grid_fits
#print axioms TasakaFour.Column.Curvature.Written.pair

end
end TasakaFour.Column.Curvature
