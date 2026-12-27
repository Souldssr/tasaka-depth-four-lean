import FourFaceRecovery

/-! # Reading the four-letter bracket on a moving face -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m k : ℕ}

def FaceRead (q : Rows n) : Prop :=
  ∀ k d r : ℕ, k+d+r=n → 1≤r → k+3≤d → 3*r≤4*k+3 →
    stamp r (level (face (values q) d) k) = 0

def probeFace (n k r : ℕ) : Rows n →ₗ[ℚ] Slice where
  toFun q := level (face (values q) (n-k-r)) k
  map_add' q w := by
    funext i j
    simp only [level,face,bracket,frontComm,backComm,Pi.add_apply,values_add]
    ring
  map_smul' a q := by
    funext i j
    simp only [level,face,bracket,frontComm,backComm,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,values_smul]
    ring

def observeFace (n : ℕ) : Rows n →ₗ[ℚ] Tests 3 n :=
  LinearMap.pi fun k => LinearMap.pi fun i =>
    (stamp (i.val+1)).comp (probeFace n k.val (i.val+1))

theorem observeFace_zero (t : observeFace n q = 0) : FaceRead q := by
  intro k d r sm pos kd hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have h : i < depth 3 n k := by unfold depth; omega
  have z := congrFun (congrFun t ⟨k,by omega⟩) ⟨i,h⟩
  change stamp (i+1) (level (face (values q) (n-k-(i+1))) k) = 0 at z
  rwa [show n-k-(i+1)=d by omega] at z

section
variable (e : Vanishes (Z n) q) (b : Box n m (values q))
variable (w : PairZero (values q)) (hm : 3 ≤ m)
include e b w hm

theorem face_short (h : TriJac (n-m) (face (values q) m))
    (i j k : ℕ) (near : m ≤ k+2) : face (values q) m i j k = 0 := by
  have u := top_two (equation_of_column e) b (end_zero e) hm
  have z (a x : ℕ) : lowerSum (level (face (values q) m) k) a x = 0 := by
    rw [h.move,← neg_eq_zero,← middle_sum (equation_of_column e) b w]
    unfold middleFace frontComm
    rw [u.left m k x a (by omega),u.mid x m k a (by omega)]
    ring
  have sk := fun x y => h.skew x y k
  have t := jump_detect (halves (level (face (values q) m) k)) (i+j) (fun a x _ => by
    rw [halves_jump (f:=level (face (values q) m) k) sk,z,neg_zero]) i j rfl
  exact (halves_eq (f:=level (face (values q) m) k) sk i j).symm.trans (sub_eq_zero.mpr t)

theorem read_binary (u : FaceRead q) :
    headBinary (values q) m ↔ ∀ i j k, face (values q) m i j k = 0 := by
  rw [binary_iff_tri (equation_of_column e) b w]
  constructor
  · intro p i j k
    by_contra ne
    obtain ⟨l,c,v⟩ := p.peak ⟨i,j,k,ne⟩
    obtain ⟨x,y,t,r,h,nz⟩ := p.top_quarter c v
    have sm : l+3 ≤ m := by
      by_contra bad
      exact nz (face_short e b w hm p _ _ _ (by omega))
    have mn : m ≤ n := by have := (bracket_bound b _ _ _ _ nz).1; omega
    have z := u l m (x+y) (by omega) (by omega) sm (by omega)
    exact nz (stamp_zero (f:=level (face (values q) m) l)
      (fun _ _ => p.skew _ _ _) (p.scale c) z x y rfl)
  intro z
  refine ⟨fun i j k h => (h (z i j k)).elim,fun i j k => ?_,fun i j k => ?_,?_⟩
  · rw [z,z,neg_zero]
  · rw [z,z,z,add_zero,add_zero]
  intro a x y _
  simp [z]

end

#print axioms TasakaFour.Column.Curvature.observeFace_zero
#print axioms TasakaFour.Column.Curvature.face_short
#print axioms TasakaFour.Column.Curvature.read_binary
end
end TasakaFour.Column.Curvature
