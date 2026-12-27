import BrownEval
import BrownCount

/- Count fixed arrays by unique sorted representatives, with no division
   by orbit sizes at points having repeated entries. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {n : ℕ}

private theorem fixed_count {I : Type} [Fintype I] (p : Submodule ℚ (Coeff n))
    (idx : Idx n → I) (rep : I → Idx n) (e : ∀ i, idx (rep i) = i)
    (mem : ∀ a : I → ℚ, a ∘ idx ∈ p)
    (const : ∀ r ∈ p, ∀ u, r u = r (rep (idx u))) : finrank ℚ p = Fintype.card I := by
  let f : (I → ℚ) →ₗ[ℚ] Coeff n :=
    { toFun := fun a => a ∘ idx
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro a b h
    funext i
    have t : a (idx (rep i)) = b (idx (rep i)) := congrFun h (rep i)
    rwa [e] at t
  have h : range f = p := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact mem a
    · intro r hr
      exact ⟨r ∘ rep,funext (fun u => (const r hr u).symm)⟩
  rw [← h,finrank_range_of_inj inj,finrank_pi]

private theorem shape_ext {m : ℕ} {k : Fin m → ℕ} {u v : Σ i : Fin m, Fin (k i)}
    (h : u.1.val=v.1.val) (t : u.2.val=v.2.val) : u = v := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  have h' : i=j := Fin.ext h
  subst j
  have t' : a=b := Fin.ext t
  subst b
  rfl

private abbrev A (n : ℕ) := Σ i : Fin (n+1), Fin (i.val/2+1)
private def keyA (u : Idx n) : A n :=
  ⟨⟨u.a+u.b,by have := u.total; omega⟩,⟨min u.a u.b,by dsimp; omega⟩⟩

private def repA (v : A n) : Idx n :=
  ⟨v.2.val,v.1.val-v.2.val,n-v.1.val,by omega⟩

theorem front_dim (n : ℕ) : finrank ℚ (front n) = countFront n := by
  have e (v : A n) : keyA (repA v) = v := by
    apply shape_ext <;> simp only [keyA,repA] <;> omega
  have a (r : A n → ℚ) : r ∘ keyA ∈ front n := by
    intro u
    apply congrArg r
    apply shape_ext <;> simp [keyA,exchange,add_comm,min_comm]
  have b (r : Coeff n) (hr : r ∈ front n) (u : Idx n) : r u = r (repA (keyA u)) := by
    have := u.total
    rcases le_total u.a u.b with h|h
    · apply congrArg r
      apply Idx.ext <;> simp only [repA,keyA] <;> omega
    · refine (hr u).trans (congrArg r ?_)
      apply Idx.ext <;> simp [repA,keyA,exchange] <;> omega
  rw [fixed_count _ keyA repA e a b,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => i/2+1) (n+1)

private abbrev B (n : ℕ) := Σ i : Fin (n/3+1), Fin ((n-3*i.val)/2+1)

private def keyB (u : Idx n) : B n :=
  let a := min u.a (min u.b u.c)
  let c := max u.a (max u.b u.c)
  ⟨⟨a,by have := u.total; unfold a; omega⟩,
    ⟨n-c-2*a,by have := u.total; dsimp [a,c]; omega⟩⟩

private def repB (v : B n) : Idx n :=
  ⟨v.1.val,v.1.val+v.2.val,n-2*v.1.val-v.2.val,by omega⟩

private theorem sym_const (r : Coeff n) (hr : r ∈ symmetric n) (u : Idx n) :
    r u = r (repB (keyB u)) := by
  have e : ∀ v, r v = r (exchange n v) := hr.1
  have b : ∀ v, r v = r (back n v) := hr.2
  have := u.total
  have ord : u.a ≤ u.b ∧ u.b ≤ u.c ∨ u.a ≤ u.c ∧ u.c ≤ u.b ∨
      u.b ≤ u.a ∧ u.a ≤ u.c ∨ u.b ≤ u.c ∧ u.c ≤ u.a ∨
      u.c ≤ u.a ∧ u.a ≤ u.b ∨ u.c ≤ u.b ∧ u.b ≤ u.a := by omega
  rcases ord with h|h|h|h|h|h
  · apply congrArg r
    apply Idx.ext <;> simp only [repB,keyB] <;> omega
  · rw [b u]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,back] <;> omega
  · rw [e u]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange] <;> omega
  · rw [e u,b (exchange n u)]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange,back] <;> omega
  · rw [b u,e (back n u)]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange,back] <;> omega
  · rw [b u,e (back n u),b (exchange n (back n u))]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange,back] <;> omega

theorem symmetric_dim (n : ℕ) : finrank ℚ (symmetric n) = countSym n := by
  have e (v : B n) : keyB (repB v) = v := by
    apply shape_ext <;> simp only [keyB,repB] <;> omega
  have a (r : B n → ℚ) : r ∘ keyB ∈ symmetric n := by
    constructor
    · intro u
      apply congrArg r
      apply shape_ext <;> simp [keyB,exchange,min_left_comm,max_left_comm]
    · intro u
      apply congrArg r
      apply shape_ext <;> simp [keyB,back,min_comm,max_comm]
  rw [fixed_count _ keyB repB e a sym_const,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => (n-3*i)/2+1) (n/3+1)

end
end BrownThree
