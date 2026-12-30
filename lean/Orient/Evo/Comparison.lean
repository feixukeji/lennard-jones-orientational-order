import Orient.Design.Boundary

/-! Supremum comparison on a fixed finite volume. Only pointwise time derivatives
are used. In particular, the sector or the time of a maximizing sequence may vary. -/
noncomputable section
open Set
namespace Orient.Evo

lemma increasing {f d : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d t) (Icc 0 1) t)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ d t) : MonotoneOn f (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

variable {ι : Type*} {f d : ι → ℝ → ℝ}

/-- Bounded jump generators are contractions even on an arbitrary index set.
An upper bound `S` on a time slice bounds the generator from above by
`K * (S - f i t)` where `K` bounds its total rate. -/
theorem comparison
    (hf : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f i) (d i t) (Icc 0 1) t)
    (h₀ : ∀ i, f i 0 ≤ 0) (hb : ∃ B, ∀ i, ∀ t ∈ Icc (0:ℝ) 1, f i t ≤ B)
    {K : ℝ} (hk : 0 ≤ K)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ S : ℝ, 0 ≤ S → (∀ i, f i t ≤ S) →
      ∀ i, d i t ≤ K * (S - f i t)) :
    ∀ i, ∀ t ∈ Icc (0:ℝ) 1, f i t ≤ 0 := by
  let A := insert (0:ℝ) {y | ∃ i t, t ∈ Icc (0:ℝ) 1 ∧ f i t = y}
  let S := sSup A
  have z : (0:ℝ) ∈ A := mem_insert _ _
  have b : BddAbove A := by
    obtain ⟨B,hB⟩ := hb
    refine ⟨max 0 B,?_⟩
    rintro y (rfl|⟨i,t,ht,rfl⟩)
    · exact le_max_left _ _
    · exact (hB i t ht).trans (le_max_right _ _)
  have sp : 0 ≤ S := le_csSup b z
  have upper (t) (ht : t ∈ Icc (0:ℝ) 1) (i) : f i t ≤ S :=
    le_csSup b (Or.inr ⟨i,t,ht,rfl⟩)
  have v : S ≤ S - S / Real.exp K := by
    refine csSup_le ⟨0,z⟩ ?_
    rintro y (rfl|⟨i,t,ht,rfl⟩)
    · exact sub_nonneg.mpr (div_le_self sp (Real.one_le_exp hk))
    let g := fun u => Real.exp (K*u) * (S - f i u)
    have mono : MonotoneOn g (Icc 0 1) := by
      apply increasing (d := fun u => Real.exp (K*u)*K*(S-f i u) + Real.exp (K*u)*(-d i u))
      · intro u hu
        have h := ((hasDerivWithinAt_id u (Icc 0 1)).const_mul K).exp
        rw [mul_one] at h
        exact h.mul ((hf i u hu).const_sub S)
      intro u hu
      have h := hd u hu S sp (upper u hu) i
      linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (K*u)).le]
    have m := mono (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [g,mul_zero,Real.exp_zero,one_mul] at m
    have l := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hk ht.2)) (sub_nonneg.mpr (upper t ht i))
    have q : S / Real.exp K ≤ S - f i t :=
      (div_le_iff₀ (Real.exp_pos K)).mpr (by linarith [h₀ i])
    linarith
  have s : S ≤ 0 := by
    by_contra! h
    linarith [div_pos h (Real.exp_pos K)]
  exact fun i t ht => (upper t ht i).trans s

/-- A source of size `E` increases the initial uniform upper bound by at most `t*E`. -/
theorem source_bound
    (hf : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f i) (d i t) (Icc 0 1) t)
    {B E K : ℝ} (h₀ : ∀ i, f i 0 ≤ B)
    (hb : ∃ M, ∀ i, ∀ t ∈ Icc (0:ℝ) 1, f i t ≤ M) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ S : ℝ, (∀ i, f i t ≤ S) →
      ∀ i, d i t ≤ K * (S - f i t) + E) :
    ∀ i, ∀ t ∈ Icc (0:ℝ) 1, f i t ≤ B + E*t := by
  let g := fun i t => f i t - (B + E*t)
  have dg (i) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (g i) (d i t - E) (Icc 0 1) t := by
    have h := ((hasDerivWithinAt_id t (Icc 0 1)).const_mul E).const_add B
    rw [mul_one] at h
    exact (hf i t ht).sub h
  have b : ∃ M, ∀ i, ∀ t ∈ Icc (0:ℝ) 1, g i t ≤ M := by
    obtain ⟨M,h⟩ := hb
    exact ⟨M-B,fun i t ht => sub_le_sub (h i t ht)
      (le_add_of_nonneg_right (mul_nonneg he ht.1))⟩
  have step (t) (ht : t ∈ Icc (0:ℝ) 1) (S : ℝ) (_ : 0 ≤ S) (h : ∀ i, g i t ≤ S) (i) :
      d i t - E ≤ K * (S - g i t) := by
    have u := hd t ht (S+(B+E*t)) (fun j => sub_le_iff_le_add.mp (h j)) i
    unfold g
    linarith
  have h := comparison (d := fun i t => d i t - E) dg
    (fun i => sub_nonpos.mpr (by simpa using h₀ i)) b hk step
  exact fun i t ht => sub_nonpos.mp (h i t ht)

end Orient.Evo
