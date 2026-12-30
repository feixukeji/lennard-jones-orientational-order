import LJLow.CrCutoffs

/-! # Lemma 11.2. Support, relabelling, displacement and the product derivative -/

open Set Filter Topology

namespace LJ.Low
open LJ LowStatement

variable {ℓ τ Cψ : ℝ} {R N : ℕ} {B S : Finset Site} {θ₀ θ₁ : ℝ → ℝ} {ψ : Plane → ℝ}

/-- Relabelling does not change the set used to test for patterns. -/
theorem crField_relabel (x : Fin N → Plane) (e : Equiv.Perm (Fin N)) :
    crField θ₀ θ₁ ψ B ℓ τ R S (x ∘ e) = crField θ₀ θ₁ ψ B ℓ τ R S x ∘ e := by
  have h : frozenConf ℓ S (x ∘ e) = frozenConf ℓ S x := by
    unfold frozenConf
    rw [e.surjective.range_comp]
  funext i
  simp only [crField, h, Function.comp_apply]

theorem crField_wall (hψ : WallCut ℓ Cψ S ψ) {x : Fin N → Plane} {i : Fin N}
    {p : Site} (hp : p ∉ S) (hd : ‖x i - triPoint ℓ p‖ ≤ 2 * ℓ) :
    crField θ₀ θ₁ ψ B ℓ τ R S x i = 0 := by
  rw [crField, hψ.zero _ p hp hd, zero_smul]

theorem crField_close {x : Fin N → Plane} {i : Fin N} {y : Plane} (hy : y ∈ frozenConf ℓ S x)
    (hne : y ≠ x i) (hd : ‖y - x i‖ ≤ 8 / 10 * ℓ) : crField θ₀ θ₁ ψ B ℓ τ R S x i = 0 := by
  have hn : ¬∃ Φ, IsPattern ℓ τ R (frozenConf ℓ S x) (x i) Φ := by
    rintro ⟨Φ, h⟩
    have he := h.sep 0 (zero_mem_patSet R) y hy (by rwa [h.zero])
    rw [h.zero] at he
    exact he.not_ge hd
  rw [crField, patField, dite_eq_right hn, smul_zero]

theorem crField_bound (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ τ : ℝ, 0 < ℓ → 0 < τ → τ ≤ 1 / 100 →
      ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Cψ S ψ, WallCut ℓ Cψ S ψ →
      ∀ (N : ℕ) (x : Fin N → Plane) (i : Fin N), ‖crField θ₀ θ₁ ψ B ℓ τ R S x i‖ ≤ C * τ * ℓ := by
  obtain ⟨C, hc, h⟩ := pattern_displacement hR hB hr hs
  refine ⟨2 * C, by positivity, ?_⟩
  intro ℓ τ hℓ hτ ht θ₀ θ₁ hθ Cψ S ψ hψ N x i
  obtain ⟨ha, hb⟩ := hψ.mem (x i)
  rw [crField, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  unfold patField
  split_ifs with hex
  · have hf := hex.choose_spec
    rw [show 2 * C * τ = C * (2 * τ) by ring]
    exact h ℓ τ _ hℓ (by positivity) (by linarith) _ _ hθ _ _ _ hf (pattern_edges hℓ hf)
  · rw [norm_zero]; positivity

lemma patCut_one (hθ : Cutoffs θ₀ θ₁) (hτ : 0 < τ) {Y : Set Plane} {Φ : Site → Plane}
    (hb : ∀ v ∈ patSet R, ∀ k, v + Local.eu k ∈ patSet R →
      |‖Φ (v + Local.eu k) - Φ v‖ ^ 2 / ℓ ^ 2 - 1| ≤ τ)
    (hy : ∀ v ∈ patSet R, ∀ y ∈ Y, y ≠ Φ v → 0.9 ≤ ‖y - Φ v‖ / ℓ) :
    patCut θ₀ θ₁ ℓ τ R Y Φ = 1 := by
  unfold patCut
  refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul 1)
  · refine Finset.prod_eq_one fun v hv => Finset.prod_eq_one fun k _ => ?_
    split_ifs with hk
    · exact hθ.one₀ _ (by rw [abs_div, abs_of_pos hτ, div_le_one hτ]; exact hb v hv k hk)
    · rfl
  · refine Finset.prod_eq_one fun v hv => ?_
    refine finprod_mem_eq_one_of_forall_eq_one ?_
    exact fun y h => hθ.one₁ _ (hy v hv y h.1 h.2)

/-! The product of cutoff factors cannot amplify the gradient by more
than the square root of the number of factors. -/
section Products
variable {ι E : Type*} [DecidableEq ι]

lemma single_failure (s : Finset ι) (t : ι → ℝ) (h : ∀ i ∈ s, t i ∈ Icc (0 : ℝ) 1) :
    ∑ i ∈ s, (1 - t i) * ∏ j ∈ s.erase i, t j ≤ 1 - ∏ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs := fun i (hi : i ∈ s) => h i (Finset.mem_insert_of_mem hi)
    have ht := h a (Finset.mem_insert_self _ _)
    have he : ∀ i ∈ s, (1 - t i) * ∏ j ∈ (insert a s).erase i, t j =
        t a * ((1 - t i) * ∏ j ∈ s.erase i, t j) := by
      intro i hi
      have hne : a ≠ i := by rintro rfl; contradiction
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.prod_insert ha,
      Finset.sum_congr rfl he, ← Finset.mul_sum]
    have hp := Finset.prod_le_one₀ (fun i hi => (hs i hi).1) fun i hi => (hs i hi).2
    nlinarith [mul_le_mul_of_nonneg_left (ih hs) ht.1, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp)]

lemma cutoff_sum (s : Finset ι) (t : ι → ℝ) (h : ∀ i ∈ s, t i ∈ Icc (0 : ℝ) 1) :
    ∑ i ∈ s, √(1 - t i) * ∏ j ∈ s.erase i, t j ≤ √(s.card : ℝ) := by
  let g := fun i => √(1 - t i) * ∏ j ∈ s.erase i, t j
  have h1 : ∑ i ∈ s, g i ^ 2 ≤ 1 := by
    refine (Finset.sum_le_sum ?_).trans ((single_failure s t h).trans
      (sub_le_self _ (Finset.prod_nonneg fun j hj => (h j hj).1)))
    intro i hi
    have hs := fun j (hj : j ∈ s.erase i) => h j (Finset.mem_of_mem_erase hj)
    have h0 := Finset.prod_nonneg fun j hj => (hs j hj).1
    have h2 := Finset.prod_le_one₀ (fun j hj => (hs j hj).1) fun j hj => (hs j hj).2
    have h3 := sub_nonneg.mpr (h i hi).2
    unfold g
    rw [mul_pow, Real.sq_sqrt h3]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one h0 h2 (by decide)) h3
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => 1) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  exact h2.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem product_derivative (s : Finset ι) (f : ι → E → ℝ) (x : E) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (h : ∀ i ∈ s, f i x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ i ∈ s, ‖fderiv ℝ (f i) x‖ ≤ C * √(1 - f i x)) :
    ‖fderiv ℝ (fun y => ∏ i ∈ s, f i y) x‖ ≤ C * √(s.card : ℝ) := by
  rw [fderiv_finsetProd hd]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (cutoff_sum s (fun i => f i x) h) hc))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hp : 0 ≤ ∏ j ∈ s.erase i, f j x := Finset.prod_nonneg fun j hj => (h j (Finset.mem_of_mem_erase hj)).1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (hb i hi) hp).trans_eq (by ring)

end Products
end LJ.Low
