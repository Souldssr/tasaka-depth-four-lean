import FourEdgeRecord
import FourEdgeCost
import FourWindow

/-!
# A second decomposition, with a shorter interval for the last maximum

First impose only the two prefix conditions and the upper cutoff on
the last entry. The kernel of restriction to the remaining high last
entries is then exactly the subspace supported in the low box.
-/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module BrownThree
variable {n : ℕ}

theorem first_ok (n : ℕ) : prefixPart n ≤ n := by unfold prefixPart; omega
theorem last_ok (n : ℕ) : endPart n ≤ n := by unfold endPart; omega

def screen (n : ℕ) := tests (first_ok n) (last_ok n)
def screening (n : ℕ) := (screen n).domRestrict (ker (Z n).mulVecLin)
def remaining (n : ℕ) := ker (screen n) ⊓ ker (Z n).mulVecLin
def high (n : ℕ) : Rows n →ₗ[ℚ] Rows (prefixPart n) where
  toFun q := q ∘ lastIn (first_ok n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def layer (n : ℕ) := (high n).domRestrict (remaining n)

theorem high_zero (hn : 35 ≤ n) (q : Rows n) :
    high n q = 0 ↔ ∀ u, q u ≠ 0 → u.d ≤ cutoff n := by
  have cut := (parameters hn).2.2.1
  constructor
  · intro h u hu
    by_contra! he
    let v : Quad (prefixPart n) :=
      ⟨u.a,u.b,u.c,u.d-(n-prefixPart n),by have := u.total; omega⟩
    have e : lastIn (first_ok n) v = u := by
      apply Quad.ext <;> dsimp [lastIn,v]
      omega
    apply hu
    rw [← e]
    exact congrFun h v
  · intro h
    funext v
    change q (lastIn (first_ok n) v) = 0
    by_contra he
    have h' := h _ he
    dsimp [lastIn] at h'
    omega

theorem from_box (hn : 35 ≤ n) {q : Rows n} (hb : q ∈ boundedSpace n (cutoff n)) :
    screen n q = 0 := by
  have cut := (parameters hn).2.2.1
  have cap : cutoff n < n-endPart n := by unfold cutoff endPart; omega
  have u (i : Head (prefixPart n)) : q ∘ firstIn (first_ok n) i = 0 := by
    funext v
    change q (firstIn (first_ok n) i v) = 0
    by_contra ne
    have := (hb.2 _ ne).1
    dsimp [firstIn] at this
    omega
  have v (i : Head (prefixPart n)) : q ∘ secondIn (first_ok n) i = 0 := by
    funext w
    change q (secondIn (first_ok n) i w) = 0
    by_contra ne
    have := (hb.2 _ ne).2.1
    dsimp [secondIn] at this
    omega
  have w : q ∘ lastIn (last_ok n) = 0 := by
    funext t
    change q (lastIn (last_ok n) t) = 0
    by_contra ne
    have := (hb.2 _ ne).2.2.2
    dsimp [lastIn] at this
    omega
  apply Prod.ext
  · funext i
    exact (congrArg (Submodule.mkQ _) (u i)).trans (map_zero _)
  · apply Prod.ext
    · funext i
      exact (congrArg (Submodule.mkQ _) (v i)).trans (map_zero _)
    · exact w

theorem Peaks.prefix_caps {q : Rows n} {A B C D : ℕ} (p : Peaks q A B C D)
    (hn : 35 ≤ n) (hz : Vanishes (Z n) q) (ht : screen n q = 0) :
    B ≤ A+1 ∧ C ≤ D ∧ (cutoff n < A → B=A+1) ∧ (cutoff n < B → B ≤ C) ∧
      D+3*n/7 ≤ n+1 := by
  obtain ⟨pa,pb,hd⟩ := tests_zero (h := first_ok n) (hr := last_ok n) ht
  obtain ⟨h₁,h₂⟩ := p.caps hz
  obtain ⟨_,_,cut,ep⟩ := parameters hn
  have ha : cutoff n < A → A < B := by
    intro h
    by_contra! h'
    obtain ⟨a,hq,he⟩ := p.first
    apply hq
    apply first_excluded hz pa a (by omega)
    intro w hw
    have := p.top w hw
    omega
  have hb : cutoff n < B → B ≤ C := by
    intro h
    by_contra! h'
    obtain ⟨b,hq,he⟩ := p.second
    apply hq
    apply second_excluded hz pb b (by omega)
    intro w hw
    have := p.top w hw
    omega
  obtain ⟨d,hq,e⟩ := p.last
  have := hd d hq
  omega

theorem low_part (hn : 35 ≤ n) :
    ker (high n) ⊓ remaining n = boundedSpace n (cutoff n) := by
  apply le_antisymm
  · rintro q ⟨hq,ht,hz⟩
    have he := vanishes_iff.mpr (mem_ker.mp hz)
    refine ⟨he,?_⟩
    intro v hv
    have ne : q ≠ 0 := fun e => hv (by rw [e]; rfl)
    obtain ⟨A,B,C,D,p⟩ := has_peaks ne
    have caps := p.prefix_caps hn he (mem_ker.mp ht)
    obtain ⟨d,hv',e⟩ := p.last
    have := (high_zero hn q).mp (mem_ker.mp hq) d hv'
    have := p.top v hv
    omega
  · intro q hq
    exact ⟨mem_ker.mpr ((high_zero hn q).mpr (fun v hv => (hq.2 v hv).2.2.2)),
      mem_ker.mpr (from_box hn hq),mem_ker.mpr (vanishes_iff.mp hq.1)⟩

theorem layer_dimension (hn : 35 ≤ n) :
    finrank ℚ (range (layer n)) + finrank ℚ (boundedSpace n (cutoff n)) =
      finrank ℚ (ker (screening n)) := by
  have h := finrank_range_add_finrank_ker (layer n)
  unfold layer at h ⊢
  rw [restrict_nullity,low_part hn] at h
  rw [screening,restrict_nullity]
  exact h

#print axioms TasakaFour.Column.low_part
#print axioms TasakaFour.Column.layer_dimension
end
end TasakaFour.Column
