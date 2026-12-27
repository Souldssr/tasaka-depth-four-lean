import FourGridBudget

/-!
# A grid of tests for a bracket symmetric in its last two letters

The double bracket test, with the dependent coordinates removed,
and a projection onto the flat space leave room for the entire
grid. The test can be replaced by any linear observation per cell.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}

def test (n : ℕ) : Rows n →ₗ[ℚ] (Grid n → ℚ) where
  toFun q u :=
    let k := (n-u.1.val)/2-u.2.2.val
    bracket (values q) u.2.1.val (u.1.val-u.2.1.val) k (n-u.1.val-k)
  map_add' q r := by
    funext u
    simp only [Pi.add_apply,bracket,frontComm,backComm,values_add]
    ring
  map_smul' c q := by
    funext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,bracket,frontComm,backComm,values_smul]
    ring

def strip (f : Tensor) : Prop :=
  ∀ i j k d, i < periodsAt (i+j) → k≤d → (k+d)/2-k < width (k+d) → bracket f i j k d = 0

theorem strip_zero (t : test n q = 0) : strip (values q) := by
  intro i j k d h kd w
  by_contra ne
  have e := (bracket_bound (unbounded_box q) i j k d ne).1
  have g : (k+d)/2-k < width (n-(i+j)) := by rwa [show n-(i+j)=k+d by omega]
  have z := congrFun t ⟨⟨i+j,by omega⟩,⟨i,h⟩,⟨(k+d)/2-k,g⟩⟩
  let x := (n-(i+j))/2-((k+d)/2-k)
  change bracket (values q) i (i+j-i) x (n-(i+j)-x)=0 at z
  rw [show i+j-i=j by omega,show x=k by unfold x; omega,show n-(i+j)-k=d by omega] at z
  exact ne z

def project (n : ℕ) : Rows n →ₗ[ℚ] flatSpace n := (flatSpace n).subtype.leftInverse

theorem project_zero (hz : Vanishes (Z n) q) (z : project n q = 0) (f : LieZero (values q)) :
    q = 0 := by
  have v : q ∈ flatSpace n :=
    ⟨mem_ker.mpr ((allBrackets_zero q).mpr f),mem_ker.mpr (vanishes_iff.mp hz)⟩
  have e : (⟨q,v⟩ : flatSpace n) = 0 :=
    (leftInverse_apply_of_inj (flatSpace n).ker_subtype (⟨q,v⟩ : flatSpace n)).symm.trans z
  exact congrArg Subtype.val e

theorem grid_sufficient (g : Rows n →ₗ[ℚ] (Grid n → ℚ))
    (h : ∀ q : Rows n, Vanishes (Z n) q → PairZero (values q) → project n q = 0 →
      g q = 0 → LieZero (values q)) : TasakaSpec.IsomorphismAt (2*n+12) := by
  obtain ⟨f,hf⟩ := pack_exists n
  let l := f.comp ((project n).prod g)
  apply order_sufficient (write l)
  intro q hz w
  have t : Written l q := w
  have c : (project n q,g q) = (0,0) := hf (t.clear.trans (map_zero f).symm)
  have u : project n q = 0 := congrArg Prod.fst c
  exact project_zero hz u (h q hz (t.pair hz) u (congrArg Prod.snd c))

structure Witness (q : Rows n) : Prop where
  eqn : Vanishes (Z n) q
  sym : PairZero (values q)
  zero : project n q = 0
  grid : strip (values q)
  live : ¬ LieZero (values q)

theorem grid_failure (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) : ∃ q : Rows n, Witness q := by
  by_contra! t
  apply h
  apply grid_sufficient (test n)
  intro q hz sym p z
  exact not_not.mp (fun ne => t q ⟨hz,sym,p,strip_zero z,ne⟩)

#print axioms TasakaFour.Column.Curvature.grid_sufficient
#print axioms TasakaFour.Column.Curvature.grid_failure

end
end TasakaFour.Column.Curvature
