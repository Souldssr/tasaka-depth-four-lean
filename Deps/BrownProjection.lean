import BrownTorus
import BrownBoundary
import BrownRest

/- The projection lemma for arbitrary polynomial functions.
   No dimension formula and no motivic hypotheses are used here. -/
namespace BrownThree
noncomputable section

def lift4 (g : Tri) (x : D) : ℂ :=
  g (x 0) (x 1) (x 2) + g (x 0) (x 1) (x 3) +
    g (x 2) (x 3) (x 0) + g (x 2) (x 3) (x 1)

private theorem liftEven {g : Tri} (h : Sym g) : IsEven4 (lift4 g) := by
  intro a b c d
  simp [lift4,h.flip1,h.flip2,h.flip3]

private theorem liftVan {g : Tri} (hp : Poly3 g) (hg : Sym g)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → lift4 g ![a,b,c,d]=0) (x : D) :
    lift4 g x = 0 := by
  have hpoly : Poly (lift4 g) :=
    (((hp _ _ _ (.var 0) (.var 1) (.var 2)).add
        (hp _ _ _ (.var 0) (.var 1) (.var 3))).add
          (hp _ _ _ (.var 2) (.var 3) (.var 0))).add
            (hp _ _ _ (.var 2) (.var 3) (.var 1))
  apply four_vanish hpoly (liftEven hg) hz
    (p := fun y => g (y 2) (y 3) (y 1)) (q := fun y => g (y 2) (y 3) (y 0))
    (r := fun y => g (y 0) (y 1) (y 3)) (s := fun y => g (y 0) (y 1) (y 2)) _ _ _ _ _ x
  all_goals first | (intro z y; simp [dilate]) | (intro y; unfold lift4; ring)

private theorem liftPlane {f : Tri} (hg : Sym (gForm f))
    (he : ∀ x y z, evenSum f x y z = 0)
    (a b c d : ℂ) (h : a+b+c+d=0) : lift4 (gForm f) ![a,b,c,d] = 0 := by
  have hd : d = -a-b-c := by linear_combination h
  subst d
  let x := (a+c)/2
  let y := (a+b)/2
  let z := (b+c)/2
  have h1 : f x y z = gForm f a b c := by
    rw [fromG f]
    unfold x y z
    congr 1 <;> ring
  have h2 : f (-x) (-y) z = gForm f c (-a-b-c) b := by
    rw [fromG f,hg.front c]
    unfold x y z
    congr 1 <;> ring
  have h3 : f (-x) y (-z) = gForm f a b (-a-b-c) := by
    rw [fromG f,hg.front a]
    unfold x y z
    congr 1 <;> ring
  have h4 : f x (-y) (-z) = gForm f c (-a-b-c) a := by
    rw [fromG f]
    unfold x y z
    congr 1 <;> ring
  have e := he x y z
  unfold evenSum at e
  rw [h1,h2,h3,h4] at e
  simp [lift4]
  linear_combination e

def remainder (g : Tri) (x y : ℂ) : ℂ := g x 0 y + g y 0 0

private theorem split_g {g : Tri} (hg : Sym g) (h0 : ∀ w, lift4 g w = 0) :
    (∀ u v w, g u v w = remainder g u w + remainder g v w) ∧
    (∀ u v, remainder g u v + remainder g v u = 0) := by
  have r (u v w t : ℂ) : g u v w + g u v t + g w t u + g w t v = 0 :=
    h0 ![u,v,w,t]
  have l (u : ℂ) : g 0 0 u + 2*g u 0 0 = 0 := by
    have e := hg.cyc 0 0 u
    rw [hg.front 0 u] at e
    linear_combination e
  have bk (u v : ℂ) : g u v 0 = g u 0 0 + g v 0 0 := by
    linear_combination (r u v 0 0 - l u - l v) / 2
  constructor
  · intro u v w
    unfold remainder
    linear_combination r u v w 0 - r u 0 w 0 - r v 0 w 0 - bk u v
  · intro u v
    unfold remainder
    linear_combination r u 0 v 0

theorem project_injective {f : Tri} (hp : Poly3 f) (hn : NegAll f)
    (hs : Shuff f) (ht : Shuff (sharp f)) (h : NoPositive f) :
    ∀ x y z, f x y z = 0 := by
  have hh := hsym hn hs ht
  have hg := gsym hn hs ht
  have h0 := liftVan hp.gForm hg (liftPlane hg (evenSum_zero hn hs ht h))
  obtain ⟨dec,anti⟩ := split_g hg h0
  have hk : Rest (remainder (gForm f)) := by
    refine ⟨?_,anti,?_⟩
    · intro a b
      simp only [remainder,hg.flip1]
    · intro a b c
      have e := hh.cyc a b c
      rw [hG f,hG f,hG f,dec,dec,dec] at e
      exact e
  have hpoly : ∀ a b : Four, Poly a → Poly b →
      Poly (fun x => remainder (gForm f) (a x) (b x)) := by
    intro a b ha hb
    exact (hp.gForm _ _ _ ha (.cn 0) hb).add (hp.gForm _ _ _ hb (.cn 0) (.cn 0))
  intro x y z
  rw [fromG f,dec,hk.vanish hpoly,hk.vanish hpoly,add_zero]

end
end BrownThree
