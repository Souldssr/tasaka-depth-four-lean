import BrownSymmetry

/- Recover the zero-exponent faces.  Here evenSum is four times the
   ordinary even part when the polynomial has even total degree. -/
namespace BrownThree
noncomputable section

def evenSum (f : Tri) : Tri := fun x y z =>
  f x y z + f (-x) (-y) z + f (-x) y (-z) + f x (-y) (-z)

def trim (g : Tri) : Tri := fun x y z =>
  g x y z - g 0 y z - g x 0 z - g x y 0 + g x 0 0 + g 0 y 0 + g 0 0 z - g 0 0 0

def NoPositive (f : Tri) : Prop := ∀ x y z, trim (evenSum f) x y z = 0

variable {f : Tri}
private theorem face (hh : Sym (hForm f)) (x y : ℂ) :
    f 0 x y = hForm f x y (y-x) := by
  rw [fromH f,zero_sub,zero_add,hh.flip2]

private theorem face_swap (hh : Sym (hForm f)) (x y : ℂ) :
    f 0 x y = f 0 y x := by
  rw [face hh,face hh,hh.front,← neg_sub y x,hh.flip3]

private theorem middle (hh : Sym (hForm f)) (hs : Shuff f) (x y : ℂ) :
    f x 0 y = -2*f 0 x y := by
  have hc := hs.cyc 0 x y
  rw [hs.rev x y 0, face_swap hh y x, hs.rev y 0 x] at hc
  linear_combination hc

private theorem axes (hh : Sym (hForm f)) (hs : Shuff f) (x : ℂ) :
    f 0 x 0 = 0 ∧ f x 0 0 = 0 ∧ f 0 0 x = 0 := by
  have he : f x 0 0 = f 0 x 0 := by
    rw [fromH f x, face hh]
    simp only [sub_zero,add_zero,zero_sub,hh.flip3]
    exact hh.front _ _ _
  have hc := middle hh hs x 0
  have ha : f 0 x 0 = 0 := by linear_combination (he - hc) / (-3)
  exact ⟨ha, he.trans ha, (hs.rev 0 0 x).trans (he.trans ha)⟩

private theorem diagonal (hg : Sym (gForm f)) (x y : ℂ) :
    f x y x = -2*hForm f x (y-x) y := by
  have eq : f x y x = gForm f y y (2*x-y) := by
    rw [fromG f]; congr 1 <;> ring
  have he : gForm f y (2*x-y) y = hForm f x (y-x) y := by
    unfold gForm
    congr 1 <;> ring
  have hc := hg.cyc y y (2*x-y)
  rw [hg.front (2*x-y) y,he] at hc
  rw [eq]
  linear_combination hc

private theorem diagonal_pair (hh : Sym (hForm f)) (hg : Sym (gForm f)) (x y : ℂ) :
    f x y x + f y x y = 2*f 0 x y := by
  rw [diagonal hg,diagonal hg, face hh, ← neg_sub y x,hh.flip2,hh.front x (y-x)]
  linear_combination -2 * hh.cyc x y (y-x)

private theorem opposite (hh : Sym (hForm f)) (x y : ℂ) :
    f x y (-x) = hForm f y (2*x) y := by
  rw [fromH f,show x - -x = 2*x by ring,show x + -x - y = -y by ring,hh.flip3]

private theorem oppG (hh : Sym (hForm f)) (x y : ℂ) :
    2*f x y (-x) + gForm f (2*y) 0 (2*x) = 0 := by
  have eq : gForm f (2*y) 0 (2*x) = hForm f y y (2*x) := by
    unfold gForm
    congr 1 <;> ring
  have hc := hh.cyc y y (2*x)
  rw [hh.front (2*x) y] at hc
  rw [opposite hh,eq]
  linear_combination hc

private theorem opposite_pair (hh : Sym (hForm f)) (hg : Sym (gForm f)) (hs : Shuff f)
    (x y : ℂ) :
    f x y (-x) + f y x (-y) = f 0 x y + f 0 x (-y) := by
  have h1 : f x 0 y = hForm f 0 (x-y) (x+y) := by
    rw [fromH f,sub_zero]
  have h2 : f x 0 (-y) = hForm f 0 (x+y) (x-y) := by
    rw [fromH f,sub_neg_eq_add,sub_zero,sub_eq_add_neg x y]
  have h3 : hForm f (x-y) (x+y) 0 = gForm f (2*x) (2*y) 0 := by
    unfold gForm
    rw [hh.front]
    congr 1 <;> ring
  have e := hh.cyc 0 (x-y) (x+y)
  rw [hh.front (x+y) 0,h3,← h1,← h2,middle hh hs,middle hh hs] at e
  have k := hg.cyc (2*x) (2*y) 0
  rw [hg.front 0 (2*x)] at k
  linear_combination (oppG hh x y + oppG hh y x - k + e) / 2

theorem evenSum_diag {f : Tri} (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f))
    (x y : ℂ) : evenSum f x y x + evenSum f y x y = 2*evenSum f 0 x y := by
  have hh := hsym hn hs ht
  have hg := gsym hn hs ht
  have e (a b : ℂ) :
      evenSum f a b a = f a b a + f a (-b) a + 2*f a b (-a) := by
    have t1 := hn a b (-a)
    have t2 := hn a (-b) a
    rw [neg_neg] at t1 t2
    unfold evenSum
    rw [t1,t2,opposite hh a (-b),hh.flip1,hh.flip3,← opposite hh]
    ring
  have d := diagonal_pair hh hg x (-y)
  have l := hn y (-x) y
  rw [neg_neg] at l
  rw [l] at d
  have u := hn 0 x (-y)
  rw [neg_zero,neg_neg] at u
  have v := hn 0 x y
  rw [neg_zero] at v
  rw [e,e]
  unfold evenSum
  rw [neg_zero,u,v]
  linear_combination diagonal_pair hh hg x y + d + 2 * opposite_pair hh hg hs x y

theorem evenSum_zero (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f)) (h : NoPositive f)
    (x y z : ℂ) : evenSum f x y z = 0 := by
  have hh := hsym hn hs ht
  have swap (u v : ℂ) : evenSum f 0 u v = evenSum f 0 v u := by
    unfold evenSum
    simp only [neg_zero]
    linear_combination face_swap hh u v + face_swap hh (-u) v
      + face_swap hh u (-v) + face_swap hh (-u) (-v)
  have eq (u v w : ℂ) : evenSum f u v w =
      evenSum f 0 v w - 2*evenSum f 0 u w + evenSum f 0 u v := by
    have e := h u v w
    unfold trim at e
    have axis (a : ℂ) := axes hh hs a
    have aux (a b : ℂ) : evenSum f a b 0 = evenSum f 0 a b := by
      rw [swap]
      unfold evenSum
      simp only [neg_zero]
      linear_combination hs.rev a b 0 + hs.rev (-a) (-b) 0
        + hs.rev (-a) b 0 + hs.rev a (-b) 0
    have mid (a b : ℂ) : evenSum f a 0 b = -2*evenSum f 0 a b := by
      simp only [evenSum,neg_zero,middle hh hs]
      ring
    have z1 (a : ℂ) : evenSum f a 0 0 = 0 := by
      simp [evenSum,(axis a).2.1,(axis (-a)).2.1]
    have z2 (a : ℂ) : evenSum f 0 a 0 = 0 := by simp [evenSum,(axis a).1,(axis (-a)).1]
    have z3 (a : ℂ) : evenSum f 0 0 a = 0 := by
      simp [evenSum,(axis a).2.2,(axis (-a)).2.2]
    rw [mid,aux,z1,z2,z3,z3] at e
    linear_combination e
  have rel (u v : ℂ) : evenSum f 0 u v = evenSum f 0 u u + evenSum f 0 v v := by
    have e := evenSum_diag hn hs ht u v
    rw [eq u v u,eq v u v,swap v u] at e
    linear_combination e / 2
  have zz (u : ℂ) : evenSum f 0 u u = 0 := by linear_combination -rel u u
  have allz (u v : ℂ) : evenSum f 0 u v = 0 := by rw [rel,zz,zz,add_zero]
  rw [eq,allz,allz,allz]
  ring

end
end BrownThree
