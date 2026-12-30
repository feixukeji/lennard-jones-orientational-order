import LJLow.CrGoodBoxes

/-! # The square and energy scales of equation (Mparam) -/

open Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair
variable {m n ℓ : ℝ}

noncomputable def layer (β : ℝ) := β ^ (1 / 300 : ℝ)
noncomputable def budget (ℓ β M : ℝ) := 70 * (ℓ ^ 2)⁻¹ * β⁻¹ * M ^ 2 * Real.log β

/-- A choice in ℓ/4 times the integers. -/
noncomputable def side (ℓ β : ℝ) := (⌈β ^ (1/30:ℝ) / (ℓ/4)⌉₊ : ℝ) * (ℓ/4)

lemma side_bounds (hl : 0 < ℓ) {β : ℝ} (hb : 0 < β) :
    β ^ (1/30:ℝ) ≤ side ℓ β ∧ side ℓ β < β ^ (1/30:ℝ) + ℓ := by
  unfold side
  refine ⟨(div_le_iff₀ (by positivity : 0 < ℓ / 4)).mp (Nat.le_ceil _),?_⟩
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ β ^ (1/30:ℝ)/(ℓ/4))
  have h' := mul_lt_mul_of_pos_right h (show 0 < ℓ/4 by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at h'
  linarith

lemma layer_large : Tendsto layer atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/300)

theorem budget_small (hl : 0 < ℓ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ M : ℝ, β ^ (1/30:ℝ) ≤ M → M < β ^ (1/30:ℝ) + ℓ → budget ℓ β M ≤ ε := by
  let c := ε * ℓ ^ 2 / 280
  have hc : 0 < c := by unfold c; positivity
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 14/15)).bound hc
  filter_upwards [eventually_gt_atTop (1:ℝ), hlog,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/30)).eventually (eventually_ge_atTop ℓ)] with β hb h hℓ
  intro M hm hm'
  have hb0 : 0 < β := by linarith
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hp := Real.log_nonneg hb.le
  change ‖Real.log β‖ ≤ c * ‖β ^ (14/15:ℝ)‖ at h
  rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (by positivity : 0 ≤ β ^ (14/15:ℝ))] at h
  have h2 := pow_le_pow_left₀ hM.le (by linarith : M ≤ 2 * β ^ (1/30:ℝ)) 2
  have h3 := mul_le_mul h2 h hp (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hb0.le, mul_mul_mul_comm,← Real.rpow_add hb0,
    show (1/30:ℝ) * (↑(2:ℕ) : ℝ) + 14/15 = 1 by norm_num, Real.rpow_one] at h3
  unfold budget
  unfold c at h3
  field_simp
  linarith

theorem scale_separation (P : SPair m n ℓ) (hl : 0 < ℓ) :
    ∀ᶠ β : ℝ in atTop, ∀ (G : Ker) (Q : Finset Plane), ∀ N (x : Mob N), Function.Injective x →
    let M := side ℓ β
    let ρ := layer β
    ∀ i, x i ∈ interiors (good P G Q M ρ (budget ℓ β M) x) M (19 * ρ) →
      ∀ j, i ≠ j → 8/10 * ℓ ≤ ‖x i - x j‖ := by
  obtain ⟨e,he,h⟩ := good_separation P hl
  filter_upwards [eventually_gt_atTop (0:ℝ),layer_large.eventually (eventually_ge_atTop ℓ),
    budget_small hl he] with β hb hρ hu
  exact fun G Q N x hi => h G Q _ _ _ hρ
    (hu _ (side_bounds hl hb).1 (side_bounds hl hb).2) N x hi

end LJ.Low.Index
