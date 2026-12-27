import FourPairDual
import FourWeaveIff
import FourBracketRank
import FourPairTrace

/-! # The double difference of a right null vector annihilating all Lie words -/
namespace TasakaFour.Column
noncomputable section
open Finset LinearMap Module Moments DisjointPairs
variable {n : ℕ} {w : Rows n}

def allBrackets (n : ℕ) : Rows n →ₗ[ℚ] Rows n where
  toFun q u := bracket (values q) u.a u.b u.c u.d
  map_add' x y := by
    funext v
    simp only [Pi.add_apply,bracket,frontComm,backComm,values_add]
    ring
  map_smul' r w := by
    funext v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,bracket,frontComm,backComm,values_smul]
    ring

def flatSpace (n : ℕ) := ker (allBrackets n) ⊓ ker (Z n).mulVecLin

theorem unbounded_box (w : Rows n) : Box n n (values w) := by
  apply boxed
  intro u _
  have := u.total
  omega

theorem allBrackets_zero (w : Rows n) : allBrackets n w = 0 ↔ LieZero (values w) := by
  constructor
  · intro h a b c d
    by_contra ne
    have ht := (bracket_bound (unbounded_box w) a b c d ne).1
    exact ne (congrFun h ⟨a,b,c,d,ht⟩)
  · intro h
    funext u
    exact h u.a u.b u.c u.d

theorem mem_flat (h : w ∈ flatSpace n) : Equation n (values w) ∧ CentralCuts (values w) := by
  have e := equation_of_column (vanishes_iff.mpr (mem_ker.mp h.2))
  exact ⟨e,((allBrackets_zero w).mp (mem_ker.mp h.1)).central e (unbounded_box w)⟩

def doubleDiff (n : ℕ) : Rows n →ₗ[ℚ] Rows n where
  toFun q v := reflectPair (diffL (values q) v.c v.d) v.a v.b / (scale v.c * scale v.d)
  map_add' x y := by
    funext v
    simp only [Pi.add_apply,reflectPair,diffL,values_add]
    ring
  map_smul' r w := by
    funext v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,reflectPair,diffL,values_smul]
    ring

theorem doubleDiff_fixed (h : w ∈ flatSpace n) : doubleDiff n w ∈ fixed n := by
  obtain ⟨he,hc⟩ := mem_flat h
  constructor
  · apply mem_ker.mpr
    apply join_ext
    intro k l ht i j
    rw [first_block]
    let f := diffL (values w) j.val (l-j.val)
    let s := (scale j.val * scale (l-j.val))⁻¹
    have e : (fun u => doubleDiff n w (join4 ht u j)) =
        s • (fun u : Head k => reflectPair f u.val (k-u.val)) := by
      funext u
      change reflectPair f u.val (k-u.val) / _ = _ * _
      rw [div_eq_inv_mul]
      rfl
    rw [e,map_smul,reflect_period k f (fun a b _ =>
      hc.left_two he (unbounded_box w) _ _ a b),smul_zero]
    rfl
  · apply mem_ker.mpr
    rw [LinearMap.sub_apply,id_apply,sub_eq_zero]
    funext u
    rw [halfTurn_apply]
    change reflectPair (diffL (values w) u.a u.b) u.c u.d / (scale u.a * scale u.b) =
      reflectPair (diffL (values w) u.c u.d) u.a u.b / (scale u.c * scale u.d)
    rw [reflectPair,reflectPair,hc.lr u.c u.d u.a u.b,hc.lr u.c u.d u.b u.a]
    unfold diffL diffR
    ring

theorem doubleDiff_zero (h : w ∈ flatSpace n) (z : doubleDiff n w = 0) : w = 0 := by
  obtain ⟨he,hc⟩ := mem_flat h
  have ds (c d a b : ℕ) : diffL (values w) c d a b = diffL (values w) c d b a := by
    by_cases ht : a+b+c+d=n
    · have e : reflectPair (diffL (values w) c d) a b / (scale c * scale d) = 0 :=
        congrFun z ⟨a,b,c,d,ht⟩
      have ne (a b : ℕ) := mul_ne_zero (scale_ne a) (scale_ne b)
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((div_eq_zero_iff.mp e).resolve_right
        (ne c d))).resolve_right (ne a b))
    · simp only [diffL,values,dite_eq_right (show c+d+a+b≠n by omega),dite_eq_right (show d+c+a+b≠n by omega),
        dite_eq_right (show c+d+b+a≠n by omega),dite_eq_right (show d+c+b+a≠n by omega)]
  have g (c d a b : ℕ) : values w c d a b = values w d c a b := by
    have e := hc.left_two he (unbounded_box w) c d b a
    rw [two,jump_vanish (fun i j _ => ds c d i j),add_zero] at e
    exact sub_eq_zero.mp e
  have t (a b c d : ℕ) : extractPair (values w) a b c d = 0 := by
    rw [extractPair,jump_vanish (fun i j _ => g i j c d),neg_zero]
  funext u
  have e := congrFun (congrFun (congrFun (congrFun
    (hc.weave_extract he (unbounded_box w)) u.a) u.b) u.c) u.d
  rw [weave,t,t,t,values_at] at e
  exact e.symm.trans (by simp)

def toFixed (n : ℕ) : flatSpace n →ₗ[ℚ] fixed n :=
  ((doubleDiff n).domRestrict (flatSpace n)).codRestrict (fixed n)
    (fun w => doubleDiff_fixed w.property)

theorem toFixed_injective (n : ℕ) : Function.Injective (toFixed n) := by
  apply ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro w hw
  exact Subtype.ext (doubleDiff_zero w.property (congrArg Subtype.val (mem_ker.mp hw)))

theorem flat_upper (n : ℕ) : 2 * finrank ℚ (flatSpace n) ≤ countSqr n + countDiag n := by
  rw [← dim_nested_kernel,(fixedEquiv n).finrank_eq]
  exact Nat.mul_le_mul_left _ (finrank_le_finrank_of_injective (toFixed_injective n))

#print axioms TasakaFour.Column.doubleDiff_fixed
#print axioms TasakaFour.Column.flat_upper
end
end TasakaFour.Column
