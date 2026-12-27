import BrownTorus

/-!
# Inverting paired translations of the third argument

The normalized average is triangular by degree in the last argument.
The inverse is needed only on finite sums of polynomials.
-/
namespace TasakaFour.Mixed
noncomputable section
open BrownThree Polynomial Finset

def shiftX (f : Tri) : Tri := fun x y z =>
  (f x y (z+x) + f x y (z-x))/2

def shiftY (f : Tri) : Tri := fun x y z =>
  (f x y (z+y) + f x y (z-y))/2

def both (f : Tri) : Tri := shiftX (shiftY f)

theorem shiftX_poly {f : Tri} (hf : Poly3 f) : Poly3 (shiftX f) := by
  intro x y z p q r
  simp only [shiftX,div_eq_mul_inv]
  exact ((hf _ _ _ p q (r.add p)).add (hf _ _ _ p q (r.sub p))).mul (.cn _)

theorem shiftY_poly {f : Tri} (hf : Poly3 f) : Poly3 (shiftY f) := by
  intro x y z p q r
  simp only [shiftY,div_eq_mul_inv]
  exact ((hf _ _ _ p q (r.add q)).add (hf _ _ _ p q (r.sub q))).mul (.cn _)

theorem cancel_line {g : ℂ → ℂ} (hg : Poly1 g) (a : ℂ)
    (e : ∀ t, g (t+a) + g (t-a) = 0) (z : ℂ) : g z = 0 := by
  by_cases h : a = 0
  · have k := e z
    rw [h,add_zero,sub_zero] at k
    linear_combination k/2
  have step (t : ℂ) : g (t+4*a) = g t := by
    have p := e (t+a)
    have q := e (t+3*a)
    rw [add_sub_cancel_right] at p
    rw [show t+3*a+a=t+4*a by ring,show t+3*a-a=t+a+a by ring] at q
    linear_combination q - p
  obtain ⟨p,hp⟩ := hg
  have line : Poly1 (fun t => g (t*(4*a)) - g 0) :=
    ⟨p.comp (X*C (4*a)) - C (g 0),fun t => by simp [hp]⟩
  have k (n : ℕ) : g (n*(4*a)) - g 0 = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rwa [Nat.cast_succ,add_mul,one_mul,step]
  have eq (w : ℂ) : g w = g 0 := by
    have hn : (4:ℂ)*a ≠ 0 := mul_ne_zero (by norm_num) h
    simpa only [div_mul_cancel₀ w hn,sub_eq_zero] using line.naturals k (w/(4*a))
  have v := e 0
  rw [eq (0+a),eq (0-a)] at v
  linear_combination eq z + v/2

theorem shiftX_inj {f g : Tri} (hf : Poly3 f) (hg : Poly3 g)
    (e : ∀ x y z, shiftX f x y z = shiftX g x y z) : f = g := by
  funext x y z
  have p : Poly1 (fun t => f x y t - g x y t) :=
    ((hf _ _ _ (.cn x) (.cn y) (.var 0)).sub (hg _ _ _ (.cn x) (.cn y) (.var 0))).line
      (u := fun t _ => t) (fun _ => ⟨X,fun t => by simp⟩)
  apply sub_eq_zero.mp
  apply cancel_line p x _ z
  intro t
  have k := e x y t
  unfold shiftX at k
  linear_combination 2 * k

theorem both_inj {f g : Tri} (hf : Poly3 f) (hg : Poly3 g)
    (e : ∀ x y z, both f x y z = both g x y z) : f = g := by
  have r := shiftX_inj (shiftY_poly hf) (shiftY_poly hg) e
  funext x y z
  have p : Poly1 (fun t => f x y t - g x y t) :=
    ((hf _ _ _ (.cn x) (.cn y) (.var 0)).sub (hg _ _ _ (.cn x) (.cn y) (.var 0))).line
      (u := fun t _ => t) (fun _ => ⟨X,fun t => by simp⟩)
  apply sub_eq_zero.mp
  apply cancel_line p y _ z
  intro t
  have k : shiftY f x y t = shiftY g x y t := by rw [r]
  unfold shiftY at k
  linear_combination 2 * k

theorem sum_four {ι : Type*} {s : Finset ι} {f : ι → Four}
    (h : ∀ i ∈ s, Poly (f i)) : Poly (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.cn 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

def HasLift (f : Tri) : Prop := ∃ g : Tri, Poly3 g ∧ ∀ x y z, both g x y z = f x y z

theorem HasLift.sum {ι : Type*} {s : Finset ι} {f : ι → Tri}
    (h : ∀ i ∈ s, HasLift (f i)) : HasLift (fun x y z => ∑ i ∈ s, f i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ _ => 0,fun _ _ _ _ _ _ => .cn 0,?_⟩
    intros
    simp [both,shiftX,shiftY]
  | @insert i s hi ih =>
    obtain ⟨u,pu,eu⟩ := h i (mem_insert_self _ _)
    obtain ⟨v,pv,ev⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    refine ⟨fun x y z => u x y z + v x y z,
      fun _ _ _ a b c => (pu _ _ _ a b c).add (pv _ _ _ a b c),?_⟩
    intro x y z
    dsimp only at ev ⊢
    rw [sum_insert hi,← eu,← ev]
    unfold both shiftX shiftY
    ring

theorem HasLift.scale {f : Tri} (h : HasLift f) {a : ℂ → ℂ → ℂ}
    (p : ∀ u v : Four, Poly u → Poly v → Poly (fun t => a (u t) (v t))) :
    HasLift (fun x y z => a x y * f x y z) := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨fun x y z => a x y * g x y z,
    fun _ _ _ pu pv pw => (p _ _ pu pv).mul (hg _ _ _ pu pv pw),?_⟩
  intro x y z
  dsimp only
  rw [← e]
  unfold both shiftX shiftY
  ring

#print axioms TasakaFour.Mixed.both_inj
end
end TasakaFour.Mixed
