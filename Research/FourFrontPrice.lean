import FourRimSquares

/-! # Summing the first differences over the last index -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree


def frontLine (n s : ℕ) := frontCost s (n-s) (rimL n s)
def frontTotal (n : ℕ) := ∑ s ∈ Finset.range (rimSpan n), frontLine n s

theorem front_low {n s : ℕ} (h : s < n/2) : 4*frontLine n s ≤ (s+1)^2 := by
  have e : rimL n s = 0 := by unfold rimL cutIndex; omega
  have z (m : ℕ) : rimStripCost m 0 = 0 := by
    rw [← rimStrip_card]
    simp [RimStrip]
  rw [frontLine,e,frontCost,z,mul_zero,tsub_zero,add_zero]
  exact quarter_le _

theorem front_high {n h x : ℕ} (hh : h=n/2) (hx : h+x<rimSpan n) :
    4*frontLine n (h+x) + (5*n-8*h-6-8*x)^2 ≤
      (2*n-3*h-3-3*x)^2 + 4*(2*n-3*h-2-3*x)^2 + 1 := by
  let l := rimL n (h+x)
  let m := n-(h+x)-l
  have e : h+x+1-2*l = 2*n-3*h-3-3*x := by
    unfold l rimL cutIndex
    unfold rimSpan at hx
    omega
  have v : m=2*n-3*h-2-3*x := by
    unfold m l rimL cutIndex
    unfold rimSpan at hx
    omega
  have w : 2*m-l=5*n-8*h-6-8*x := by
    unfold m l rimL cutIndex
    unfold rimSpan at hx
    omega
  have g : rimStripCost m l + quarterSq (2*m-l) = m^2 := by
    rw [← rimStrip_card]
    simp only [RimStrip,Fintype.card_sigma,Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun a => min l (2*a+1))]
    exact strip_total m l
  change 4*(quarterSq (h+x+1-2*l) + rimStripCost m l) + _ ≤ _
  rw [← e,← v,← w]
  have := quarter_le (h+x+1-2*l)
  have := quarter_ge (2*m-l)
  omega

theorem front_split (n h t : ℕ) (hh : h=n/2) (ht : h+t=rimSpan n) :
    4*frontTotal n + descendingSquares 8 (5*n-8*h-6) t ≤
      (∑ i ∈ Finset.range h, (i+1)^2) + descendingSquares 3 (2*n-3*h-3) t +
      4*descendingSquares 3 (2*n-3*h-2) t + t := by
  have a : 4*(∑ i ∈ Finset.range h, frontLine n i) ≤ ∑ i ∈ Finset.range h, (i+1)^2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i hi => front_low (by have := mem_range.mp hi; omega)
  have b : 4*(∑ i ∈ Finset.range t, frontLine n (h+i)) + descendingSquares 8 (5*n-8*h-6) t ≤
      descendingSquares 3 (2*n-3*h-3) t + 4*descendingSquares 3 (2*n-3*h-2) t + t := by
    have u := Finset.sum_le_sum (s:=Finset.range t) fun i hi => front_high (x:=i) hh
      (by have := mem_range.mp hi; omega)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_const,card_range,smul_eq_mul,mul_one] at u
    exact u
  rw [frontTotal,← ht,sum_range_add,mul_add]
  omega

theorem front_bound (hn : 48 ≤ n) :
    288*frontTotal n ≤ 5*n^3+6*n^2+24*n+620 := by
  let h := n/2
  let t := rimSpan n - h
  have ht : h+t = rimSpan n := by unfold t h rimSpan; omega
  have hr : 3*(h+t) ≤ 2*n+2 := by rw [ht]; unfold rimSpan; omega
  have a := front_split n h t rfl ht
  have b := squares_eight (5*n-8*h-6) t (by unfold t h rimSpan; omega)
  have c := squares_three (2*n-3*h-3) t
  have d := squares_three (2*n-3*h-2) t
  generalize frontTotal n=f at a ⊢
  rcases (show n=2*h ∨ n=2*h+1 by unfold h; omega) with e|e
  · rw [show 5*n-8*h-6=2*(h-3) by omega] at a b
    rw [show 2*n-3*h-3=h-3 by omega,show 2*n-3*h-2=h-3+1 by omega] at a
    rw [show 2*n-3*h-3=h-3 by omega] at c
    rw [show 2*n-3*h-2=h-3+1 by omega] at d
    have g : h = h-3+3 := by omega
    have j := squares_asc h
    rw [e] at hr ⊢
    generalize h-3=y at a b c d g
    rw [g] at a j hr ⊢
    nlinarith only [a,b,c,d,hr,j]
  · rw [show 5*n-8*h-6=2*(h-1)+1 by omega] at a b
    rw [show 2*n-3*h-3=h-1 by omega,show 2*n-3*h-2=h-1+1 by omega] at a
    rw [show 2*n-3*h-3=h-1 by omega] at c
    rw [show 2*n-3*h-2=h-1+1 by omega] at d
    have g : h = h-1+1 := by omega
    have j := squares_asc h
    rw [e] at hr ⊢
    generalize h-1=y at a b c d g
    rw [g] at a j hr ⊢
    nlinarith only [a,b,c,d,hr,j]

#print axioms TasakaFour.Column.Recovery.front_bound


end
end TasakaFour.Column.Recovery
