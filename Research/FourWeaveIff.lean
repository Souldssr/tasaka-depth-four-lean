import FourColumnWeave

/-! # Exact description of the part annihilating Lie words -/
namespace TasakaFour.Column
noncomputable section
variable {n m : ℕ} {q p : Tensor}

theorem CentralCuts.extract (h : CentralCuts q) (he : Equation n q) (hb : Box n m q) :
    PairTensor (extractPair q) :=
  ⟨h.extract_sym he hb,fun a b c d => h.extract_two he hb a b d c⟩

theorem CentralCuts.weave_extract (h : CentralCuts q) (he : Equation n q) (hb : Box n m q) :
    weave (extractPair q) = q := by
  funext a b c d
  have s := h.extract_sym he hb
  rw [weave,s a b c d,s a c b d]
  have j := jump_eq (a := d) (b := b) (f := fun i j => q i j a c)
    (h := fun i j => q a i j c) (fun i j _ => h.lm i j a c)
  have k := jump_eq (a := d) (b := c) (f := fun i j => q i j a b)
    (h := fun i j => q a b i j) (fun i j _ => h.lr i j a b)
  unfold extractPair
  rw [j,k]
  linear_combination -move_all he hb d a b c

namespace PairTensor

theorem left (h : PairTensor p) (i j a b : ℕ) :
    diffL (weave p) i j a b = p a b i j - p a b j i := by
  unfold diffL weave
  rw [h.sym i j a b,h.sym j i a b,h.sym i a j b,h.sym i b j a]
  ring

theorem middle (_h : PairTensor p) (i j a b : ℕ) :
    between (weave p) i j a b = p a b i j - p a b j i := by
  unfold between weave
  ring

theorem right (_h : PairTensor p) (i j a b : ℕ) :
    diffR (weave p) i j a b = p a b i j - p a b j i := by
  unfold diffR weave
  ring

theorem central (h : PairTensor p) : CentralCuts (weave p) :=
  ⟨fun _ _ _ _ => (h.left _ _ _ _).trans (h.middle _ _ _ _).symm,
    fun _ _ _ _ => (h.middle _ _ _ _).trans (h.right _ _ _ _).symm⟩

theorem extract_weave (h : PairTensor p) : extractPair (weave p) = p := by
  funext a b c d
  have j := jump_eq (a := b) (b := a) (f := fun i j => weave p i j c d)
    (h := fun i j => p c d i j) (fun i j _ => h.left i j c d)
  rw [extractPair,j,h.sym a b c d]
  have e := h.eqn c d b a
  unfold two at e
  linear_combination -e

theorem equation (h : PairTensor p) (n : ℕ) : Equation n (weave p) := by
  intro a b c d _
  have i := jump_flip a b (fun i j => weave p i j c d)
  have j := jump_flip a c (fun i j => weave p b i j d)
  have k := jump_flip a d (fun i j => weave p b c i j)
  rw [jump_eq (h := fun i j => p c d i j) (fun i j _ => h.left i j c d)] at i
  rw [jump_eq (h := fun i j => p b d i j) (fun i j _ => h.middle i j b d)] at j
  rw [jump_eq (h := fun i j => p b c i j) (fun i j _ => h.right i j b c)] at k
  have x := h.eqn c d a b
  have y := h.eqn b d a c
  have z := h.eqn b c a d
  have e : weave p b c d a = p b c d a + p b d c a + p c d b a := by
    rw [weave,h.sym b a c d]
  unfold two at x y z
  linear_combination i + j + k + x + y + z + e

end PairTensor

theorem lie_zero_iff (he : Equation n q) (hb : Box n m q) :
    LieZero q ↔ ∃! p, PairTensor p ∧ weave p = q := by
  constructor
  · intro hz
    have h := hz.central he hb
    refine ⟨extractPair q,⟨h.extract he hb,h.weave_extract he hb⟩,?_⟩
    rintro p ⟨hp,e⟩
    rw [← e,hp.extract_weave]
  · rintro ⟨p,⟨hp,rfl⟩,_⟩
    exact hp.central.lieZero

#print axioms TasakaFour.Column.PairTensor.equation
#print axioms TasakaFour.Column.PairTensor.extract_weave
#print axioms TasakaFour.Column.lie_zero_iff
end
end TasakaFour.Column
