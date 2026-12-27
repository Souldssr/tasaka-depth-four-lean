import FourTailData

/-! # Identifying the observations that survive at an extremal position -/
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

def LocalFace (q : Rows n) (m : ℕ) : Prop :=
  ∀ k r : ℕ, k+m+r=n → 1≤r → k+3≤m → 3*r≤4*k+3 →
    stamp r (level (face (values q) m) k) = 0

def LocalUpper (q : Rows n) (d : ℕ) : Prop :=
  ∀ k r : ℕ, k+d+r=n → 1≤r → k+3≤d → 9*r≤4*k+9 →
    values q 0 (r-1) k (d+1) = 0 ∧ (stamp r (before q (d-1) (k+1))).2 = 0

theorem tail_zero_of_above (p : Peaks q A B C D) (h : max C D < m) :
    readTail n m q = 0 := by
  have z (a b i j : ℕ) (t : m ≤ i ∨ m ≤ j) : values q a b i j = 0 := by
    by_contra u
    have := p.val _ _ _ _ u
    omega
  have x (k : ℕ) : readFront n m k q = 0 := by
    funext i j
    simp [readFront,level,justFront,frontComm,z _ _ _ m (Or.inr le_rfl)]
  apply Prod.ext
  · funext i
    simp [readTail,readMarked,x]
  funext i
  let r := startR n (m+1) + i.val + 1
  let k := n-(m+1)-r
  have u := i.isLt
  unfold startR stopR at u
  have a : n-k-r=m+1 := by unfold k r startR; omega
  have y : before q (n-k-r-1) (k+1) = 0 := by
    funext i j
    simp [before,leftFace,a,z _ _ m _ (Or.inl le_rfl)]
  change (values q 0 (r-1) k (n-k-r+1),(stamp r (before q (n-k-r-1) (k+1))).2) = (0,0)
  rw [y,map_zero,z _ _ _ _ (Or.inr (by omega))]
  rfl

theorem local_face (p : Peaks q A B C D) (h : A < m) (u : readTail n m q = 0) :
    LocalFace q m := by
  have z (a b c : ℕ) : values q m a b c = 0 := by
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  have f : face (values q) m = justFront (values q) m := by
    funext i j k
    simp only [face,justFront,bracket,backComm,z,sub_zero,add_zero]
  intro k r t pos kd hr
  have l : r-startR n m-1 < stopR 3 n m - startR n m := by unfold stopR startR; omega
  have v : readMarked n m q = 0 := congrArg Prod.fst u
  have w := congrFun v ⟨_,l⟩
  let i := startR n m + (r-startR n m-1) + 1
  change stamp i (level (justFront (values q) m) (n-m-i)) = 0 at w
  rwa [show i = r by unfold i startR; omega,show n-m-r=k by omega,← f] at w

theorem local_upper (u : readTail n m q = 0) : LocalUpper q (m+1) := by
  intro k r t pos kd hr
  have l : r-startR n (m+1)-1 < stopR 9 n (m+1) - startR n (m+1) := by
    unfold stopR startR; omega
  have v : readLedge n (m+1) q = 0 := congrArg Prod.snd u
  have w := congrFun v ⟨_,l⟩
  let i := startR n (m+1) + (r-startR n (m+1)-1) + 1
  let a := n-(m+1)-i
  change (values q 0 (i-1) a (n-a-i+1),(stamp i (before q (n-a-i-1) (a+1))).2) = (0,0) at w
  have hi : i = r := by unfold i startR; omega
  rw [show a=k by unfold a; omega,hi,show n-k-r=m+1 by omega] at w
  exact ⟨congrArg Prod.fst w,congrArg Prod.snd w⟩

#print axioms TasakaFour.Column.Curvature.local_face
#print axioms TasakaFour.Column.Curvature.local_upper
end
end TasakaFour.Column.Curvature
