import BrownDifference

/- Integrating the two commutation identities attached to a quadrilateral.
   All functions are homogeneous of a fixed degree over ℚ. -/
namespace BrownThree
noncomputable section
variable {d : ℕ} {p g h : Q3}

def step (h : Q3) : Q3 := fun x y z => h x z y - h x (z-y) (-y)

structure Closed (h : Q3) : Prop where
  r : ∀ x y z, h (y-x) y z = -h x y z
  s : ∀ x y z, h x y (y-z) = -h x y z
  n : ∀ x y z, h (-x) (-y) (-z) = h x y z
  row : ∀ x y z, step h x y z - step h (x+z) y z =
    step h x z y - step h (x+y) z y
  col : ∀ x y z, step h x y z - step h x y (z+y) =
    step h z y x - step h z y (x+y)

theorem Closed.diagonal (hc : Closed h) (x y z : ℚ) :
    h (x-y) (z-y) (-y) = h (x-z) (y-z) (-z) := by
  rw [show x-y = z-y-(z-x) by ring,hc.r,
    show -y = (z-y)-z by ring,hc.s,neg_neg]
  simpa only [neg_sub,neg_neg] using hc.n (x-z) (y-z) (-z)

private theorem reflection (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (hh : H d h) (x y z : ℚ) :
    p x y z - p (z-x) y z = h x z y := by
  have hg := (hp.sub (hp.comp (H.zz.sub H.xx) H.yy H.zz)).sub (hh.comp H.xx H.zz H.yy)
  have p0 : ∀ u v w, p (u+v) v w - p (w-(u+v)) v w - h (u+v) w v =
      p u v w - p (w-u) v w - h u w v := by
    intro u v w
    have a := e u v w
    have b := e (w-(u+v)) v w
    unfold step at a b
    rw [show w-(u+v)+v=w-u by ring,hc.r,
      show w-(u+v)=w-v-u by ring,hc.r] at b
    rw [show w-(u+v)=w-v-u by ring]
    linear_combination -a - b
  have eq := (hg.period p0 x y z).trans (hg.period p0 (z-x) y z).symm
  rw [hc.r,show z-(z-x)=x by ring] at eq
  linear_combination eq/2

private theorem reflection_sum (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (hh : H d h) (x y z : ℚ) :
    p x y z - p (y+z-x) y z = h (x-y) (z-y) (-y) := by
  have a := reflection hp hc e hh (x-y) y z
  have b := e (x-y) y z
  unfold step at b
  rw [show z-(x-y)=y+z-x by ring] at a
  rw [sub_add_cancel] at b
  linear_combination a - b

private theorem step_symm (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (hh : H d h) (pz : ∀ y z, p 0 y z = 0) (x y z : ℚ) :
    p x y z = p x z y := by
  let g : Q3 := fun a b c => p a b c - p a c b
  have hg : H d g := hp.sub (hp.comp H.xx H.zz H.yy)
  have gs (a b c : ℚ) : g (b+c-a) b c = g a b c := by
    unfold g
    have t := reflection_sum hp hc e hh a b c
    rw [hc.diagonal] at t
    have u := reflection_sum hp hc e hh a c b
    rw [add_comm c b] at u
    linear_combination u - t
  let f : Q3 := fun a b c => g a b c - g (a+c) b c
  have hf : H d f := hg.sub (hg.comp (H.xx.add H.zz) H.yy H.zz)
  have fp (a b c : ℚ) : f (a+b) b c = f a b c := by
    unfold f g
    have r := hc.row a b c
    rw [← e,← e,← e,← e,show a+c+b=a+b+c by ring] at r
    linear_combination -r
  have gz (a b c : ℚ) : g (a+c) b c = g a b c := by
    have u := (hf.period fp a b c).trans (hf.period fp (b-a) b c).symm
    change g a b c - g (a+c) b c = g (b-a) b c - g (b-a+c) b c at u
    rw [show b-a=b+c-(a+c) by ring,gs,show b+c-(a+c)+c=b+c-a by ring,gs] at u
    linear_combination -u/2
  have t := (hg.comp H.xx H.zz H.yy).period (fun a b c => gz a c b) x z y
  change p x y z - p x z y = p 0 y z - p 0 z y at t
  rw [pz,pz,sub_self] at t
  exact sub_eq_zero.mp t

private theorem glue (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (pz : ∀ y z, p 0 y z = 0) (x y z : ℚ) :
    p x y z + p z y 0 = p z y x + p x y 0 := by
  let g : Q3 := fun a b c => p a b c - p c b a
  have hg : H d g := hp.sub (hp.comp H.zz H.yy H.xx)
  let f : Q3 := fun a b c => g a b c - g a b (c+b)
  have hf : H d f := hg.sub (hg.comp H.xx H.yy (H.zz.add H.yy))
  have fp (a b c : ℚ) : f (a+b) b c = f a b c := by
    unfold f g
    have r := hc.col a b c
    rw [← e,← e,← e,← e] at r
    linear_combination -r
  let k : Q3 := fun a b c => g c b a - g 0 b a
  have hk : H d k := (hg.comp H.zz H.yy H.xx).sub (hg.comp H.zero H.yy H.xx)
  have kp (a b c : ℚ) : k (a+b) b c = k a b c := by
    unfold k
    have u := hf.period fp c b a
    unfold f at u
    linear_combination -u
  have t := hk.period kp z y x
  unfold k g at t
  simp only [pz] at t
  linear_combination t

theorem Closed.integrate (hc : Closed h) (hh : H d h) :
    ∃ s, H d s ∧ (∀ x y z, s x y z = s z y x) ∧
      (∀ x y z, s x y z = s x z y) ∧
      ∀ x y z, s x y z - s (y-x) y z = h x y z := by
  have hs : H d (step h) :=
    (hh.comp H.xx H.zz H.yy).sub (hh.comp H.xx (H.zz.sub H.yy) H.yy.neg)
  obtain ⟨q,hq,e⟩ := hs.primitive (by simp [step])
  let p : Q3 := fun a b c => q a b c - q 0 b c
  have hp : H d p := hq.sub (hq.comp H.zero H.yy H.zz)
  have ep (a b c : ℚ) : p a b c - p (a+b) b c = step h a b c := by
    unfold p
    rw [← e,diffY]
    ring
  have pz (b c : ℚ) : p 0 b c = 0 := sub_self _
  have sy := step_symm hp hc ep hh pz
  have gl := glue hp hc ep pz
  have hsp := (hp.add (hp.comp H.zz H.yy H.zero)).add (hp.comp H.yy H.zero H.zero)
  refine ⟨_,hsp,?_,?_,?_⟩
  · intro x y z
    rw [gl]
  · intro x y z
    have t := gl z 0 y
    rw [sy z 0 y,sy y 0 z] at t
    rw [sy x y z]
    linear_combination t
  · intro x y z
    have a := reflection hp hc ep hh x z y
    rw [sy x z y,sy (y-x) z y] at a
    linear_combination a

end
end BrownThree
