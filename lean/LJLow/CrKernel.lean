import LJLow.CrFourier

/-! # Kernel moments, choice of the averaging set and displacement bounds -/

open Set
namespace LJ.Low
open LJ LowStatement

variable {B : Finset Site} {R : ℕ}

lemma fieldKer_even (h : ∀ v ∈ B, rot60 v ∈ B) (v : Site) : fieldKer B (-v) = fieldKer B v := by
  have he : -v = rot60 (rot60 (rot60 v)) := by ext <;> simp [rot60]
  rw [he, fieldKer_rot h, fieldKer_rot h, fieldKer_rot h]

lemma fieldKer_mass (hB : B.Nonempty) (hs : ∀ v, fieldKer B v ≠ 0 → v ∈ patSet R) :
    ∑ v ∈ patSet R, fieldKer B v = 0 := by
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h1 : ∀ v : Site, chS v 0 = 1 := by simp [chS, ch]
  have hm : meanSymbol B 0 = 1 := by
    simp [meanSymbol, trigPoly, h1, hc.ne']
  have h2 := kernel_symbol hs 0
  rw [hm] at h2
  apply Complex.ofReal_injective
  simpa [trigPoly, h1, Complex.ofReal_sum] using h2

lemma fieldKer_linear (hB : ∀ v ∈ B, rot60 v ∈ B) (R : ℕ) (f : Site → ℝ)
    (hf : ∀ v, f (-v) = -f v) : ∑ v ∈ patSet R, fieldKer B v * f v = 0 := by
  have hn : ∀ v ∈ patSet R, -v ∈ patSet R := by
    intro v hv
    rw [mem_patSet] at hv ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]; omega
  have he : ∑ v ∈ patSet R, fieldKer B v * f v = -(∑ v ∈ patSet R, fieldKer B v * f v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij Neg.neg hn neg_injective.injOn
      (fun v hv => ⟨-v, hn v hv, neg_neg _⟩) fun v _ => ?_
    rw [fieldKer_even hB, hf, mul_neg, neg_neg]
  linarith

lemma fieldKer_in_ball (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∀ v, fieldKer B v ≠ 0 → v ∈ patSet R := by
  intro v hv
  rw [mem_patSet_iff]
  have := hs v hv
  omega

/-- Both bounds in the display labelled eq:k0, together with the
cancellation on affine displacements used below. -/
theorem kernel_estimates (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    1 - 40 / (B.card : ℝ) ≤ fieldKer B 0 ∧
    ∑ v ∈ patSet R, fieldKer B v ^ 2 ≤ 1 ∧
    ∑ v ∈ patSet R, fieldKer B v = 0 ∧
    ∑ v ∈ patSet R, fieldKer B v * v.1 = 0 ∧
    ∑ v ∈ patSet R, fieldKer B v * v.2 = 0 :=
  ⟨fieldKer_diag hB (zero_mem_patSet R) (fieldKer_in_ball hs), fieldKer_sq (fieldKer_in_ball hs),
    fieldKer_mass hB (fieldKer_in_ball hs), fieldKer_linear hr R (fun v => v.1) (by simp),
    fieldKer_linear hr R (fun v => v.2) (by simp)⟩

/-- The order of choices is B first and then the pattern radius. -/
theorem kernel_choice {η : ℝ} (hη : 0 < η) :
    ∃ B : Finset Site, B.Nonempty ∧ (∀ v ∈ B, rot60 v ∈ B) ∧ 1 - η ≤ fieldKer B 0 ∧
      ∃ R : ℕ, 2 ≤ R ∧ (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) := by
  obtain ⟨d, hd⟩ := exists_nat_ge (40 / η)
  let B := patSet d
  have hb : B.Nonempty := ⟨0, zero_mem_patSet d⟩
  have hr : ∀ v ∈ B, rot60 v ∈ B := fun _ hv => rot60_mem.mpr hv
  obtain ⟨R, hR, hs⟩ := fieldKer_radius B
  have hcard : d ≤ B.card := by
    rw [← Finset.card_range d]
    refine Finset.card_le_card_of_injOn (fun i => ((i : ℤ), (0 : ℤ))) ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      rw [Finset.mem_coe, mem_patSet]
      dsimp only; omega
    · intro i _ j _ he
      exact Int.ofNat_inj.mp (congrArg Prod.fst he)
  refine ⟨B, hb, hr, ?_, R, hR, hs⟩
  have hp : (0 : ℝ) < B.card := by exact_mod_cast hb.card_pos
  have h1 : 40 / η ≤ (B.card : ℝ) := hd.trans (by exact_mod_cast hcard)
  have h2 : 40 / (B.card : ℝ) ≤ η := (div_le_iff₀ hp).mpr (by
    rw [div_le_iff₀ hη] at h1; linarith)
  exact (sub_le_sub_left h2 _).trans (kernel_estimates hb hr hs).1

private lemma unit_mul {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x * y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

private lemma unit_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ s, f i ∈ Icc (0 : ℝ) 1) :
    ∏ i ∈ s, f i ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i hi => (h i hi).1, Finset.prod_le_one₀ (fun i hi => (h i hi).1) fun i hi => (h i hi).2⟩

private lemma unit_finprod {ι : Sort*} {f : ι → ℝ} (h : ∀ i, f i ∈ Icc (0 : ℝ) 1) :
    ∏ᶠ i, f i ∈ Icc (0 : ℝ) 1 :=
  finprod_induction (· ∈ Icc (0 : ℝ) 1) ⟨zero_le_one, le_rfl⟩ (fun _ _ => unit_mul) h

lemma patCut_range {θ₀ θ₁ : ℝ → ℝ} (h : Cutoffs θ₀ θ₁) (ℓ τ : ℝ) (R : ℕ)
    (Y : Set Plane) (Φ : Site → Plane) : patCut θ₀ θ₁ ℓ τ R Y Φ ∈ Icc (0 : ℝ) 1 := by
  unfold patCut
  refine unit_mul (unit_prod _ fun v _ => unit_prod _ fun k _ => ?_) (unit_prod _ fun v _ => ?_)
  · split_ifs
    · exact h.mem₀ _
    · exact ⟨zero_le_one, le_rfl⟩
  · exact unit_finprod fun y => unit_finprod fun _ => h.mem₁ _

/-- The displacement estimate from the proof of Lemma 11.2(c), with a
general upper bound s on the squared bond strain. -/
theorem pattern_displacement (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ τ s : ℝ, 0 < ℓ → 0 ≤ s → s ≤ 1 / 50 →
      ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Y x Φ, IsPattern ℓ τ R Y x Φ →
      (∀ v ∈ patSet R, ∀ k, v + Local.eu k ∈ patSet R →
        |‖Φ (v + Local.eu k) - Φ v‖ ^ 2 - ℓ ^ 2| ≤ s * ℓ ^ 2) →
      ‖patVal θ₀ θ₁ B ℓ τ R Y Φ‖ ≤ C * s * ℓ := by
  obtain ⟨_, _, h0, h1, h2⟩ := kernel_estimates hB hr hs
  obtain ⟨C, hc, h⟩ := ker_model hR (fieldKer B) h0 h1 h2
  refine ⟨C, hc, ?_⟩
  intro ℓ τ s hℓ hs0 hs1 θ₀ θ₁ hθ Y x Φ hΦ hv
  obtain ⟨ha, hb⟩ := patCut_range hθ ℓ τ R Y Φ
  rw [patVal, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (h ℓ s Φ hℓ hs0 hs1 hv hΦ.orient)

end LJ.Low
