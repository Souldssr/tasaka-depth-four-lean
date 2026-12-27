import FourJointTies
import FourJointBudget

/-! # The last maximum is within three of the first one -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

theorem HighThird.mid_local (h : HighThird q C) (e : LocalFace q C) :
    ∀ i j k, mid (values q) C i j k = 0 := by
  have v (i j k : ℕ) : face (values q) C i j k = -mid (values q) C i j k := by
    unfold face bracket mid frontComm backComm between
    rw [h.out C i j k (by omega),h.out C j i k (by omega),h.out C k i j (by omega),
      h.out C k j i (by omega),h.at_last i j k]
    ring
  intro i j k
  by_contra ne
  obtain ⟨m,c,b⟩ := h.tri.peak ⟨i,j,k,ne⟩
  obtain ⟨x,y,s,p,r,nz⟩ := h.tri.top_quarter c b
  have sm : m+3 ≤ C := by
    by_contra bad
    exact nz (h.middle_short _ _ _ (by omega))
  have z := e m (x+y) (by omega) (by omega) sm (by omega)
  have p' : level (face (values q) C) m = -level (mid (values q) C) m :=
    funext fun a => funext fun d => v a d m
  rw [p',map_neg,neg_eq_zero] at z
  exact nz (stamp_zero (f:=level (mid (values q) C) m)
    (fun _ _ => h.tri.skew _ _ _) (h.tri.scale c) z x y rfl)

theorem HighThird.link_local (h : HighThird q C) (e : LocalFace q C) : HighThird.Link q C := by
  intro x y a
  apply sub_eq_zero.mp
  rw [← h.row]
  simp only [lowerSum,level,h.mid_local e,mul_zero,sum_const_zero]

theorem HighThird.exclude_local (h : HighThird q C) (bs : HighThird.LowSecond q C)
    (u : HighThird.Link q C) (v : LocalUpper q C) :
    ∀ i j k, values q i j k (C+1) = 0 := by
  by_contra! live
  obtain ⟨x,y,k,z,ka,le⟩ := h.highest u bs live
  have t := ((unbounded_box q) _ _ _ _ z).1
  obtain ⟨e,g⟩ := v k (x+y+1) (by omega) (by omega) (by omega) le
  rw [Nat.add_sub_cancel,h.bound.symm h.sym _ 0 _ _ (by omega)] at e
  have p := h.transfer u bs k 0 (x+y)
  rw [lowerSum,sum_range_one,e,mul_zero,mul_zero,show 0+1+(x+y)-0=x+y+1 by omega] at p
  have w : before q (C-1) (k+1) 0 (x+y+1) = 0 :=
    (mul_eq_zero.mp p).resolve_left (adjacent_ne 0)
  have sz : stamp (x+y+1) (before q (C-1) (k+1)) = 0 := by
    apply Prod.ext _ g
    change before q (C-1) (k+1) (x+y+1) 0 = 0
    rw [before_skew,w,neg_zero]
  obtain ⟨i,j,ij,nz⟩ := h.active u bs z
  exact nz (stamp_zero (before_skew _ _ _) (h.before_scaled bs _) sz i j ij)


namespace JointRead
variable (w : JointRead q) (p : Peaks q A B C D)
include w p

theorem near (hd : 4≤D) (a : A+3≤D) : B+2 = D ∧ A+3 = D := by
  have cap := p.caps w.eqn
  have r : C < D := by have := w.tied p (by omega) (by omega); omega
  suffices b : D ≤ B+2 by omega
  by_contra bad
  have h : HighThird q (D-1) := by
    refine ⟨w.eqn,w.sym,?_,by omega,w.edge.clear _ (by omega)⟩
    intro i j k d z
    have := p.val _ _ _ _ z
    omega
  have bs : HighThird.LowSecond q (D-1) := by
    intro i k t
    by_contra z
    have := p.val _ _ _ _ z
    omega
  obtain ⟨v,z,vd⟩ := p.last
  rw [← values_at q v,show v.d=D-1+1 by omega,
    h.exclude_local bs (h.link_local (w.marked p (by omega))) (w.upper p (by omega))] at z
  contradiction

theorem penultimate (hd : 4≤D) (a : A+3≤D) : C+1=D ∧ B+2=D ∧ A+3=D := by
  have h := w.near p hd a
  have := p.caps w.eqn
  have := w.tied p (by omega) (by omega)
  refine ⟨?_,h⟩
  by_contra bad
  obtain ⟨m,rfl⟩ : ∃ m, D=m+2 := ⟨D-2,by omega⟩
  have c : FrontBound m (values q) := by
    intro i j k d ne
    have := p.val _ _ _ _ ne
    omega
  have l : ∀ i j k d, values q i j k d ≠ 0 → d ≤ m+2 :=
    fun i j k d h => (p.val i j k d h).2.2.2
  obtain ⟨v,z,e⟩ := p.last
  rw [← values_at q v,e,c.constant w.sym (equation_of_column w.eqn) (unbounded_box q)
    (D:=m+1) (by omega) l] at z
  let k := v.a+v.b+v.c
  have nz : values q 0 0 k (m+2) ≠ 0 := by
    rw [c.constant w.sym (equation_of_column w.eqn) (unbounded_box q)
      (D:=m+1) (by omega) l,zero_add,zero_add]
    exact z
  have t := (unbounded_box q _ _ _ _ nz).1
  rcases le_or_gt m (k+1) with small|large
  · exact nz (tail_moments w.eqn c l (by omega) _ _ _ small)
  exact nz (w.upper p (d:=m+1) (by omega) k 1 (by omega) le_rfl (by omega) (by omega)).1


end JointRead

theorem joint_near (hn : 48≤n) (bad : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), JointWitness q ∧ Peaks q A B C D ∧
      max A B ≤ D ∧ D≤A+3 ∧ (A<D → (B=D ↔ C=D)) ∧ (A+3=D → C+1=D ∧ B+2=D) := by
  obtain ⟨q,A,B,C,D,w,p,lt⟩ := joint_failure hn bad
  have := w.lower p hn
  have t := w.penultimate p (by omega)
  refine ⟨q,A,B,C,D,w,p,lt,?_,fun a => w.tied p a (by omega),?_⟩
  · by_contra! v
    have := t (by omega)
    omega
  · intro a
    have := t (by omega)
    omega

#print axioms TasakaFour.Column.Curvature.joint_near
end
end TasakaFour.Column.Curvature
