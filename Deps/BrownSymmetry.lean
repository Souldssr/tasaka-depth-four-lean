import BrownPoly

/- Reduced linearized double-shuffle symmetries in depth three.
   All equations below are identities of functions on the complex field. -/
namespace BrownThree
noncomputable section

def sharp (f : Tri) : Tri := fun a b c => f a (a+b) (a+b+c)

def Shuff (f : Tri) : Prop :=
  ∀ x y z, f x y z + f y x z + f y z x = 0

theorem Shuff.rev {f : Tri} (h : Shuff f) (x y z : ℂ) : f x y z = f z y x := by
  linear_combination h x y z - h z y x

theorem Shuff.cyc {f : Tri} (h : Shuff f) (x y z : ℂ) :
    f x y z + f y z x + f z x y = 0 := by
  rw [h.rev z x y]
  linear_combination h x y z

def NegAll (f : Tri) : Prop := ∀ a b c, f (-a) (-b) (-c) = f a b c

structure Sym (f : Tri) : Prop where
  flip1 : ∀ x y z, f (-x) y z = f x y z
  flip2 : ∀ x y z, f x (-y) z = f x y z
  flip3 : ∀ x y z, f x y (-z) = f x y z
  front : ∀ x y z, f x y z = f y x z
  cyc : ∀ x y z, f x y z + f y z x + f z x y = 0

def hForm (f : Tri) : Tri := fun a b c =>
  f ((a+b+c)/2) a ((a-b+c)/2)

def gForm (f : Tri) : Tri := fun u v w =>
  hForm f ((u+v)/2) ((u-v)/2) w

theorem fromH (f : Tri) (x y z : ℂ) :
    f x y z = hForm f y (x-z) (x+z-y) := by
  unfold hForm
  congr 1 <;> ring

theorem fromG (f : Tri) (x y z : ℂ) :
    f x y z = gForm f (x+y-z) (-x+y+z) (x-y+z) := by
  unfold gForm hForm
  congr 1 <;> ring

theorem hG (f : Tri) (x y z : ℂ) :
    hForm f x y z = gForm f (x+y) (x-y) z := by
  unfold gForm
  congr 1 <;> ring

private theorem hf2 {f : Tri} (hs : Shuff f) (a b c : ℂ) :
    hForm f a (-b) c = hForm f a b c := by
  unfold hForm
  rw [hs.rev]
  congr 1
  ring

private theorem hfsharp {f : Tri} (hs : Shuff f) (a b c : ℂ) :
    hForm f a b c = sharp f ((a-b+c)/2) ((a+b-c)/2) ((-a+b+c)/2) := by
  rw [← hf2 hs a b c]
  unfold hForm sharp
  congr 1 <;> ring

theorem hsym {f : Tri} (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f)) :
    Sym (hForm f) := by
  have hswap (a b c : ℂ) : hForm f a b c = hForm f b a c := by
    rw [hfsharp hs, hfsharp hs, ht.rev]
    congr 1 <;> ring
  have h1 (a b c : ℂ) : hForm f (-a) b c = hForm f a b c := by
    rw [hswap, hf2 hs, hswap]
  refine ⟨h1, hf2 hs, ?_, hswap, ?_⟩
  · intro a b c
    rw [← h1 a b (-c), ← hf2 hs (-a) b (-c)]
    unfold hForm
    rw [← hn _ a _]
    congr 1 <;> ring
  · intro a b c
    rw [hfsharp hs, hfsharp hs, hfsharp hs]
    convert ht.cyc ((a-b+c)/2) ((a+b-c)/2) ((-a+b+c)/2) using 1
    all_goals congr 3 <;> ring

theorem gsym {f : Tri} (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f)) :
    Sym (gForm f) := by
  have hh := hsym hn hs ht
  constructor
  · intro u v w
    unfold gForm
    rw [← hh.flip1 ((-u+v)/2), ← hh.flip2 _ ((-u-v)/2),hh.front]
    congr 1 <;> ring
  · intro u v w
    unfold gForm
    rw [hh.front]
    congr 1
    ring
  · intro u v w
    exact hh.flip3 _ _ w
  · intro u v w
    unfold gForm
    rw [← hh.flip2 _ ((u-v)/2)]
    congr 1 <;> ring
  · intro u v w
    have eq (a b c : ℂ) :
        gForm f a b c = f ((a+c)/2) ((a+b)/2) ((b+c)/2) := by
      rw [fromG f]
      congr 1 <;> ring
    rw [eq,eq,eq]
    convert hs.cyc ((u+w)/2) ((u+v)/2) ((v+w)/2) using 1
    all_goals congr 3 <;> ring

theorem Poly.half {f : Four} (hf : Poly f) : Poly (fun x => f x / 2) := by
  simpa only [div_eq_mul_inv] using hf.mul (Poly.cn (2:ℂ)⁻¹)

theorem Poly3.hForm {f : Tri} (h : Poly3 f) : Poly3 (BrownThree.hForm f) := by
  intro a b c ha hb hc
  exact h _ _ _ (((ha.add hb).add hc).half) ha (((ha.sub hb).add hc).half)

theorem Poly3.gForm {f : Tri} (h : Poly3 f) : Poly3 (BrownThree.gForm f) := by
  intro a b c ha hb hc
  exact h.hForm _ _ _ (ha.add hb).half (ha.sub hb).half hc

end
end BrownThree
