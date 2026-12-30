import LJ.Poisson

/-!
# Packing estimates for uniformly separated point sets
-/

namespace LJ.Local

open LJ

lemma norm_sq_coord (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq_abs]

/-- Index of the square of side `h` containing `v`. -/
noncomputable def cellIdx (h : ℝ) (v : Plane) : ℤ × ℤ := (⌊v 0 / h⌋, ⌊v 1 / h⌋)

lemma sq_sub_lt_of_floor {h s t : ℝ} (hh : 0 < h) (e : ⌊s / h⌋ = ⌊t / h⌋) :
    (s - t) ^ 2 < h ^ 2 := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e
  rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at h1
  nlinarith [abs_nonneg (s - t), sq_abs (s - t)]

lemma norm_sq_lt_of_cellIdx_eq {h : ℝ} (hh : 0 < h) {u v : Plane}
    (e : cellIdx h u = cellIdx h v) : ‖u - v‖ ^ 2 < 2 * h ^ 2 := by
  rw [cellIdx, cellIdx, Prod.mk.injEq] at e
  rw [norm_sq_coord]
  have h0 := sq_sub_lt_of_floor hh e.1
  have h1 := sq_sub_lt_of_floor hh e.2
  simp only [PiLp.sub_apply]
  linarith

/-- Summable majorant on `ℤ²`. -/
noncomputable def gm (k : ℤ × ℤ) : ℝ := (1 + (k.1 : ℝ) ^ 2)⁻¹ * (1 + (k.2 : ℝ) ^ 2)⁻¹

lemma gm_nonneg (k : ℤ × ℤ) : 0 ≤ gm k := by unfold gm; positivity

lemma summable_gm : Summable gm :=
  summable_int_one_add_sq.mul_of_nonneg summable_int_one_add_sq
    (fun n => by positivity) (fun n => by positivity)

lemma one_add_floor_sq_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    1 + ((⌊t / h⌋ : ℤ) : ℝ) ^ 2 ≤ (3 + 2 / h ^ 2) * (1 + t ^ 2) := by
  have h1 := Int.floor_le (t / h)
  have h2 := Int.lt_floor_add_one (t / h)
  set k : ℝ := ((⌊t / h⌋ : ℤ) : ℝ) with hk
  have h3 : k ^ 2 ≤ 2 * (t / h) ^ 2 + 2 := by
    nlinarith [sq_nonneg (t / h + (t / h - k)), sq_nonneg (t / h - k - 1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (by linarith : t / h - k ≤ 1))]
  have h4 : 2 * (t / h) ^ 2 = 2 / h ^ 2 * t ^ 2 := by field_simp
  have h5 : 0 ≤ 2 / h ^ 2 := by positivity
  nlinarith [sq_nonneg t]

lemma cell_decay {h : ℝ} (hh : 0 < h) (v : Plane) :
    ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ ≤ (3 + 2 / h ^ 2) ^ 2 * gm (cellIdx h v) := by
  have hc : 0 < 3 + 2 / h ^ 2 := by positivity
  have h0 := one_add_floor_sq_le hh (v 0)
  have h1 := one_add_floor_sq_le hh (v 1)
  have hv := norm_sq_coord v
  have key : (1 + ((⌊v 0 / h⌋ : ℤ) : ℝ) ^ 2) * (1 + ((⌊v 1 / h⌋ : ℤ) : ℝ) ^ 2) ≤
      (3 + 2 / h ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 := by
    have e0 : 1 + v 0 ^ 2 ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 1)]
    have e1 : 1 + v 1 ^ 2 ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 0)]
    have f0 := h0.trans (mul_le_mul_of_nonneg_left e0 hc.le)
    have f1 := h1.trans (mul_le_mul_of_nonneg_left e1 hc.le)
    calc _ ≤ ((3 + 2 / h ^ 2) * (1 + ‖v‖ ^ 2)) * ((3 + 2 / h ^ 2) * (1 + ‖v‖ ^ 2)) :=
          mul_le_mul f0 f1 (by positivity) (by positivity)
      _ = _ := by ring
  unfold gm cellIdx
  simp only
  rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact key

/-- `S` is `ρ`-separated under `y`. -/
def Sep {ι : Type*} (ρ : ℝ) (y : ι → Plane) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ ‖y i - y j‖

lemma Sep.mono {ι : Type*} {ρ : ℝ} {y : ι → Plane} {S T : Finset ι} (h : Sep ρ y S) (hT : T ⊆ S) :
    Sep ρ y T := fun i hi j hj => h i (hT hi) j (hT hj)

/-- The basic packing estimate. -/
lemma packing {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} (S : Finset ι)
    (y : ι → Plane), Sep ρ y S → ∀ z : Plane, ∑ i ∈ S, ((1 + ‖y i - z‖ ^ 2) ^ 2)⁻¹ ≤ K := by
  classical
  have hh : 0 < ρ / 2 := by linarith
  set c : ℝ := (3 + 2 / (ρ / 2) ^ 2) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hT : 0 ≤ ∑' k, gm k := tsum_nonneg gm_nonneg
  refine ⟨c * ∑' k, gm k + 1, by positivity, fun S y hS z => ?_⟩
  set κ : _ → ℤ × ℤ := fun i => cellIdx (ρ / 2) (y i - z) with hκ
  have hinj : Set.InjOn κ S := by
    intro i hi j hj e
    by_contra hne
    have h1 := norm_sq_lt_of_cellIdx_eq hh e
    rw [sub_sub_sub_cancel_right] at h1
    have h2 := pow_le_pow_left₀ hρ.le (hS i hi j hj hne) 2
    nlinarith [sq_nonneg ρ]
  have h1 : ∑ i ∈ S, ((1 + ‖y i - z‖ ^ 2) ^ 2)⁻¹ ≤ ∑ i ∈ S, c * gm (κ i) :=
    Finset.sum_le_sum fun i _ => cell_decay hh (y i - z)
  have h2 : ∑ i ∈ S, gm (κ i) = ∑ k ∈ S.image κ, gm k := (Finset.sum_image hinj).symm
  have h3 := summable_gm.sum_le_tsum (S.image κ) (fun k _ => gm_nonneg k)
  rw [← Finset.mul_sum, h2] at h1
  have h4 := mul_le_mul_of_nonneg_left h3 hc0.le
  linarith

/-- Sum, tail and counting estimates with one constant. -/
lemma packing_all {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧
    (∀ {ι : Type} (S : Finset ι) (y : ι → Plane), Sep ρ y S → ∀ z : Plane,
      ∑ i ∈ S, ((1 + ‖y i - z‖ ^ 2) ^ 3)⁻¹ ≤ K) ∧
    (∀ {ι : Type} (S : Finset ι) (y : ι → Plane), Sep ρ y S → ∀ z : Plane, ∀ L : ℝ, 0 ≤ L →
      (∀ i ∈ S, L ≤ ‖y i - z‖) → ∑ i ∈ S, ((1 + ‖y i - z‖ ^ 2) ^ 3)⁻¹ ≤ K / (1 + L ^ 2)) ∧
    (∀ {ι : Type} (S : Finset ι) (y : ι → Plane), Sep ρ y S → ∀ z : Plane, ∀ r : ℝ, 0 ≤ r →
      (∀ i ∈ S, ‖y i - z‖ ≤ r) → (S.card : ℝ) ≤ K * (1 + r ^ 2) ^ 2) := by
  obtain ⟨K, hK, h⟩ := packing hρ
  have tail : ∀ {ι : Type} (S : Finset ι) (y : ι → Plane), Sep ρ y S → ∀ z : Plane, ∀ L : ℝ,
      0 ≤ L → (∀ i ∈ S, L ≤ ‖y i - z‖) →
      ∑ i ∈ S, ((1 + ‖y i - z‖ ^ 2) ^ 3)⁻¹ ≤ K / (1 + L ^ 2) := by
    intro ι S y hS z L hL hfar
    have h1 : ∑ i ∈ S, ((1 + ‖y i - z‖ ^ 2) ^ 3)⁻¹ ≤
        ∑ i ∈ S, (1 + L ^ 2)⁻¹ * ((1 + ‖y i - z‖ ^ 2) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have h2 := pow_le_pow_left₀ hL (hfar i hi) 2
      calc (1 + L ^ 2) * (1 + ‖y i - z‖ ^ 2) ^ 2
          ≤ (1 + ‖y i - z‖ ^ 2) * (1 + ‖y i - z‖ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 + ‖y i - z‖ ^ 2) ^ 3 := by ring
    rw [← Finset.mul_sum] at h1
    rw [div_eq_inv_mul]
    exact h1.trans (mul_le_mul_of_nonneg_left (h S y hS z) (by positivity))
  refine ⟨K, hK, fun S y hS z => ?_, tail, fun S y hS z r hr hnear => ?_⟩
  · have := tail S y hS z 0 le_rfl (fun i _ => norm_nonneg _)
    simpa using this
  · have h1 : ∑ _i ∈ S, ((1 + r ^ 2) ^ 2)⁻¹ ≤ ∑ i ∈ S, ((1 + ‖y i - z‖ ^ 2) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hnear i hi) 2
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at h1
    have h3 := h1.trans (h S y hS z)
    rwa [div_le_iff₀ (by positivity)] at h3

end LJ.Local
