import FourNorm

/-!
# The neighbourhood of three equally spaced projective directions

The estimates are pointwise, including the boundary where a difference
of two unit numbers is again a unit number.
-/
namespace TasakaFour
noncomputable section
variable {f : Form} {M : ℝ} {p q y z : ℂ}

def Tiny (u : ℂ) := ‖u‖^2 ≤ 1/90

theorem Tiny.disk {u : ℂ} (h : Tiny u) : InDisk u :=
  inDisk_of_sq (h.trans (by norm_num))

theorem Tiny.rev {u v : ℂ} (h : Tiny (u-v)) : Tiny (v-u) := by
  unfold Tiny
  rw [norm_sub_rev]
  exact h

theorem InDisk.neg {u : ℂ} (h : InDisk u) : InDisk (-u) := by
  unfold InDisk
  rw [norm_neg]
  exact h

theorem InDisk.rev {u v : ℂ} (h : InDisk (u-v)) : InDisk (v-u) := by
  unfold InDisk
  rw [norm_sub_rev]
  exact h

theorem Major.tiny_first (m : Major f M) {x y z w : ℂ}
    (hx : Tiny x) (hy : InDisk y) (hz : InDisk z) (hw : InDisk w) :
    ‖f x y z w‖ ≤ M/90 := by
  exact (m.first hx.disk hy hz hw).trans (by
    linarith only [mul_le_mul_of_nonneg_right (show ‖x‖^2 ≤ 1/90 from hx) m.nonneg])

theorem Major.tiny_third (m : Major f M) {x y z w : ℂ}
    (hx : InDisk x) (hy : InDisk y) (hz : Tiny z) (hw : InDisk w) :
    ‖f x y z w‖ ≤ M/90 := by
  refine (m _ _ _ _ hx hy hz.disk hw).trans ?_
  have hM := m.nonneg
  have a := hx.sq
  have b := hy.sq
  have c : ‖z‖^2 ≤ 1/90 := hz
  have d := hw.sq
  exact le_trans (b:=1*1*(1/90)*1*M) (by gcongr) (by linarith)

namespace Equations

theorem tiny_pair (h : Equations f) (m : Major f M)
    (hp : InDisk p) (hy : InDisk y) (hq : InDisk q) (hz : InDisk z) (a : Tiny (p-y)) :
    ‖f p y q z‖ ≤ 2*M/90 := by
  have e := h.norm_single p y q z
  rw [h.norm_swap p (p-y) q z] at e
  linarith only [e,m.tiny_first a hy hq hz,m.tiny_first a hp hq hz]

private theorem one_small (h : Equations f) (m : Major f M)
    (hp : InDisk p) (hy : InDisk y) (hq : InDisk q) (hz : InDisk z)
    (a : Tiny (p-q)) (b : InDisk (y-z)) :
    ‖f p y q z‖ ≤ ‖f p (y-z) q z‖ + ‖f p y q (y-z)‖ +
      2*M/90 + 4*‖p-q‖^2*‖y-z‖^2*M := by
  linarith only [h.norm_cross m hp hy hq hz a.disk b, m.tiny_first a hy hq hz,
    m.tiny_third hp hy a hz]

theorem two_small (h : Equations f) (m : Major f M)
    (hp : InDisk p) (hy : InDisk y) (hq : InDisk q) (hz : InDisk z)
    (a : Tiny (p-q)) (b : Tiny (y-z)) : ‖f p y q z‖ ≤ 5*M/90 := by
  have e := h.one_small m hp hy hq hz a b.disk
  rw [h.norm_swap p (y-z) q z, h.sym p y q (y-z)] at e
  have hM := m.nonneg
  have u : ‖p-q‖^2 ≤ 1/90 := a
  have v : ‖y-z‖^2 ≤ 1/90 := b
  have k : 4*‖p-q‖^2*‖y-z‖^2*M ≤ 4*(1/90)*(1/90)*M := by gcongr
  linarith only [hM,e,m.tiny_first b hp hq hz,m.tiny_third hp hy b hq,k]

theorem close_to_difference (h : Equations f) (m : Major f M)
    (hp : InDisk p) (hy : InDisk y) (hq : InDisk q) (hz : InDisk z)
    (a : Tiny (p-q)) (b : InDisk (y-z)) (c : Tiny (p-(y-z))) :
    ‖f p y q z‖ ≤ 12*M/90 := by
  have hM := m.nonneg
  have u : ‖p-q‖^2 ≤ 1/90 := a
  have v := b.sq
  have k : 4*‖p-q‖^2*‖y-z‖^2*M ≤ 4*(1/90)*1*M := by gcongr
  linarith only [h.one_small m hp hy hq hz a b, k,
    h.tiny_pair m hp b hq hz c, h.norm_div p y q (y-z),
    h.tiny_pair m hp hq hy b a, h.tiny_pair m hp b hy hq c]

/-- Feasibility of a sequence of substitutions. -/
def Route (p q y z : ℂ) : Prop :=
  InDisk (y-p) ∧ (InDisk (y-q) ∨ (InDisk (q+z) ∧ InDisk (y-p+q)))

private theorem via_route (h : Equations f) (m : Major f M)
    (hp : InDisk p) (hy : InDisk y) (hq : InDisk q) (hz : InDisk z)
    (a : Tiny (p-q)) (b : Tiny (y-p-z)) (e : Route p q y z) :
    ‖f p y q z‖ ≤ 24*M/90 := by
  let u := y-p
  have hu : InDisk u := e.1
  have j := h.norm_rev p y q z
  have k := h.two_small m hp hu hq hz a b
  have hM := m.nonneg
  rcases e.2 with g | ⟨g, hv⟩
  · have c : Tiny (u-(y-q)) := by
      rw [show u-(y-q)=q-p by unfold u; ring]
      exact a.rev
    have t := h.close_to_difference m hu hy hz hq b g c
    rw [h.sym u y z q] at t
    linarith only [j,k,t,hM]
  · let v := u+q
    have d : Tiny (v-y) := by
      rw [show v-y=q-p by unfold v u; ring]
      exact a.rev
    have t : ‖f v q y z‖ ≤ 12*M/90 := by
      have c : Tiny (v-(q- -z)) := by
        rw [show v-(q- -z)=u-z by unfold v; ring]
        exact b
      have k' : InDisk (q- -z) := by rwa [sub_neg_eq_add]
      rw [← h.neg₄ v q y z]
      exact h.close_to_difference m hv hq hy hz.neg d k' c
    have r := h.two_small m hu hv hz hy b d
    rw [h.sym u v z y] at r
    have l := h.norm_div u y q z
    have s := h.norm_plus u q y z
    have i := h.tiny_pair m hu hz hy hq b
    linarith only [j,k,l,s,r,t,i]

def Admissible (p q y z : ℂ) : Prop :=
  InDisk (y-z) ∨ Route p q y z ∨ Route p q (-z) (-y)

theorem legs (h : Equations f) (m : Major f M)
    (hp : InDisk p) (hy : InDisk y) (hq : InDisk q) (hz : InDisk z)
    (a : Tiny (p-q)) (b : Tiny (y-p-z)) (e : Admissible p q y z) :
    ‖f p y q z‖ ≤ 26*M/90 ∧ ‖f p z q y‖ ≤ 26*M/90 := by
  have hM := m.nonneg
  have dy := h.norm_div p y q z
  have dz := h.norm_div p z q y
  rw [h.sym p z y q] at dy
  rw [h.sym p y z q, h.sym p q z y] at dz
  have sm := h.tiny_pair m hp hq hy hz a
  rcases e with g | g | g
  · have c : Tiny (p-(y-z)) := by
      rw [show p-(y-z) = -(y-p-z) by ring]
      simpa only [Tiny,norm_neg] using b
    have t := h.close_to_difference m hp hy hq hz a g c
    constructor <;> linarith only [t,hM,sm,dz]
  · have t := h.via_route m hp hy hq hz a b g
    constructor <;> linarith only [t,hM,sm,dz]
  · have c : Tiny (-z-p- -y) := by
      rw [show -z-p- -y = y-p-z by ring]
      exact b
    have t := h.via_route m hp hz.neg hq hy.neg a c g
    rw [h.neg₂,h.neg₄] at t
    constructor <;> linarith only [t,hM,sm,dy]

end Equations

structure Cluster (p q y z : ℂ) : Prop where
  hp : InDisk p
  hq : InDisk q
  hy : InDisk y
  hz : InDisk z
  small : Tiny (p-q)
  left : Tiny (y-p-z)
  right : Tiny (y-q-z)
  path : Equations.Admissible p q y z
  path' : Equations.Admissible q p y z

def Six (f : Form) (M : ℝ) (p q y z : ℂ) : Prop :=
  ‖f p q y z‖ ≤ M ∧ ‖f p y q z‖ ≤ M ∧ ‖f p z q y‖ ≤ M ∧
  ‖f q y p z‖ ≤ M ∧ ‖f q z p y‖ ≤ M ∧ ‖f y z p q‖ ≤ M

theorem Cluster.bound (e : Cluster p q y z) (h : Equations f) (m : Major f M) :
    Six f (3*M/5) p q y z := by
  have ab := h.tiny_pair m e.hp e.hq e.hy e.hz e.small
  have ⟨ac,ad⟩ := h.legs m e.hp e.hy e.hq e.hz e.small e.left e.path
  have ⟨bc,bd⟩ := h.legs m e.hq e.hy e.hp e.hz e.small.rev e.right e.path'
  have cd := h.norm_div y z p q
  rw [h.norm_swap y p, h.norm_swap y q, h.sym p y z q, h.sym q y z p] at cd
  have hM := m.nonneg
  unfold Six
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ab,ac,ad,bc,bd,cd,hM]

#print axioms TasakaFour.Cluster.bound

end
end TasakaFour
