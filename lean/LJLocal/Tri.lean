import LJLocal.Packing
import LJ.Lattice
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The Gaussian volume of a point with two approximately unit edges
-/

open MeasureTheory
open scoped Real ENNReal

namespace LJ.Local

open LJ

/-- Squared distance in units of `a`. -/
noncomputable def sq (u v : Plane) : ℝ := ‖u - v‖ ^ 2 / aLJ ^ 2

open Classical in
/-- Gaussian weight of a new point `p` attached to the edge `u v`. -/
noncomputable def tri (γ τ : ℝ) (p u v : Plane) : ℝ≥0∞ :=
  if |sq u v - 1| ≤ τ ∧ |sq p u - 1| ≤ τ ∧ |sq p v - 1| ≤ τ then
    ENNReal.ofReal (Real.exp (-γ * ((sq p u - 1) ^ 2 + (sq p v - 1) ^ 2))) else 0

lemma measurable_tri {α : Type*} [MeasurableSpace α] (γ τ : ℝ) {p u v : α → Plane}
    (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => tri γ τ (p a) (u a) (v a) := by
  have h : ∀ {f g : α → Plane}, Measurable f → Measurable g →
      Measurable fun a => sq (f a) (g a) := fun hf hg =>
    ((hf.sub hg).norm.pow_const 2).div_const _
  have m : ∀ {f g : α → Plane}, Measurable f → Measurable g →
      MeasurableSet {a | |sq (f a) (g a) - 1| ≤ τ} := fun hf hg =>
    measurableSet_le (continuous_abs.measurable.comp (Measurable.sub_const (h hf hg) 1))
      measurable_const
  unfold tri
  classical
  refine Measurable.ite ((m hu hv).inter ((m hp hu).inter (m hp hv))) ?_ measurable_const
  exact (Real.measurable_exp.comp ((measurable_const.mul
    ((((h hp hu).sub_const 1).pow_const 2).add (((h hp hv).sub_const 1).pow_const 2))))).ennreal_ofReal

lemma lintegral_gauss {c : ℝ} (hc : 0 < c) (m : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-c * (x - m) ^ 2)) = ENNReal.ofReal (√(π / c)) := by
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (Real.exp (-c * x ^ 2))) m,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hc)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), integral_gaussian]

/-- The model integral in adapted coordinates. -/
lemma lintegral_tri_model {γ τ d : ℝ} (hγ : 0 < γ) (hτ1 : τ ≤ 1 / 20)
    (hd0 : 0 ≤ d) (hd : |d ^ 2 / aLJ ^ 2 - 1| ≤ τ) (F : ℝ × ℝ → ℝ≥0∞)
    (hF : ∀ q : ℝ × ℝ, F q ≠ 0 →
      |(q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1| ≤ τ ∧ |((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1| ≤ τ ∧
      F q ≤ ENNReal.ofReal (Real.exp (-γ * (((q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1) ^ 2 +
        (((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1) ^ 2))))
    (hFm : Measurable F) :
    ∫⁻ q : ℝ × ℝ, F q ≤ ENNReal.ofReal (8 * π * aLJ ^ 2 / γ) := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hd
  have hd2 := abs_le.mp hd
  have hdl : 19 / 20 * aLJ ^ 2 ≤ d ^ 2 := by
    have h : 19 / 20 ≤ d ^ 2 / aLJ ^ 2 := by linarith [hd2.1]
    rwa [le_div_iff₀ ha2] at h
  have hdu : d ^ 2 ≤ 21 / 20 * aLJ ^ 2 := by
    have h : d ^ 2 / aLJ ^ 2 ≤ 21 / 20 := by linarith [hd2.2]
    rwa [div_le_iff₀ ha2] at h
  have dl : 97 / 100 * aLJ ≤ d := by
    refine (pow_le_pow_iff_left₀ (by positivity) hd0 two_ne_zero).mp ?_
    nlinarith
  have du : d ≤ 103 / 100 * aLJ := by
    refine (pow_le_pow_iff_left₀ hd0 (by positivity) two_ne_zero).mp ?_
    nlinarith
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) dl
  set c1 : ℝ := γ * d ^ 2 / aLJ ^ 4 with hc1
  set c2 : ℝ := γ / aLJ ^ 2 with hc2
  have hc10 : 0 < c1 := by positivity
  have hc20 : 0 < c2 := by positivity
  set β0 : ℝ → ℝ := fun α => √(aLJ ^ 2 - α ^ 2) with hβ0
  set g : ℝ → ℝ≥0∞ := fun α => ENNReal.ofReal (Real.exp (-c1 * (α - d / 2) ^ 2)) with hg
  set k : ℝ → ℝ → ℝ≥0∞ := fun α β =>
    ENNReal.ofReal (Real.exp (-c2 * (β - β0 α) ^ 2)) +
      ENNReal.ofReal (Real.exp (-c2 * (β - -β0 α) ^ 2)) with hk
  have key : ∀ q : ℝ × ℝ, F q ≤ g q.1 * k q.1 q.2 := by
    intro q
    by_cases h0 : F q = 0
    · rw [h0]; exact zero_le
    obtain ⟨h1, h2, h3⟩ := hF q h0
    obtain ⟨α, β⟩ := q
    simp only at h1 h2 h3 ⊢
    obtain ⟨X, hX⟩ : ∃ X, X = (α ^ 2 + β ^ 2) / aLJ ^ 2 - 1 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = ((α - d) ^ 2 + β ^ 2) / aLJ ^ 2 - 1 := ⟨_, rfl⟩
    rw [← hX] at h1 h3
    rw [← hY] at h2 h3
    obtain ⟨b0, hbdef⟩ : ∃ b, b = β0 α := ⟨_, rfl⟩
    have hXY : X - Y = 2 * d / aLJ ^ 2 * (α - d / 2) := by
      rw [hX, hY]; field_simp; ring
    have hX' := abs_le.mp h1
    have hY' := abs_le.mp h2
    have hα : |α - d / 2| ≤ 6 / 100 * aLJ := by
      have h4 : |X - Y| ≤ 1 / 10 := by
        rw [abs_le]; constructor <;> linarith [hX'.1, hX'.2, hY'.1, hY'.2]
      rw [hXY, abs_mul, abs_of_pos (by positivity : 0 < 2 * d / aLJ ^ 2)] at h4
      rw [div_mul_eq_mul_div, div_le_iff₀ ha2] at h4
      have h5 := mul_le_mul_of_nonneg_right dl (abs_nonneg (α - d / 2))
      have : 97 / 100 * aLJ * |α - d / 2| * 2 ≤ 97 / 100 * aLJ * (6 / 100 * aLJ) * 2 := by
        nlinarith
      exact le_of_mul_le_mul_left (by linarith) (show 0 < 97 / 100 * aLJ by positivity)
    have hα' := abs_le.mp hα
    have hα0 : 0 ≤ α := by linarith [hα'.1]
    have hα1 : α ≤ 58 / 100 * aLJ := by linarith [hα'.2]
    have hα2 : α ^ 2 ≤ 34 / 100 * aLJ ^ 2 := by
      have := pow_le_pow_left₀ hα0 hα1 2
      nlinarith
    have hβ2 : 9 / 16 * aLJ ^ 2 ≤ β ^ 2 := by
      have h4 : 19 / 20 * aLJ ^ 2 ≤ α ^ 2 + β ^ 2 := by
        have h : 19 / 20 ≤ (α ^ 2 + β ^ 2) / aLJ ^ 2 := by linarith [hX'.1]
        rwa [le_div_iff₀ ha2] at h
      nlinarith
    have hβ : 3 / 4 * aLJ ≤ |β| := by
      refine (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).mp ?_
      rw [sq_abs]; linarith [show (3 / 4 * aLJ) ^ 2 = 9 / 16 * aLJ ^ 2 by ring]
    have hb2 : b0 ^ 2 = aLJ ^ 2 - α ^ 2 := by
      rw [hbdef]; exact Real.sq_sqrt (by linarith)
    have hb0 : 0 ≤ b0 := by rw [hbdef]; exact Real.sqrt_nonneg _
    have hbl : 4 / 5 * aLJ ≤ b0 := by
      refine (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 4 / 5 * aLJ) hb0 two_ne_zero).mp ?_
      linarith [show (4 / 5 * aLJ) ^ 2 = 16 / 25 * aLJ ^ 2 by ring]
    have hXb : X = (|β| - b0) * (|β| + b0) / aLJ ^ 2 := by
      have e : (|β| - b0) * (|β| + b0) = α ^ 2 + β ^ 2 - aLJ ^ 2 := by
        linear_combination (sq_abs β) - hb2
      rw [e, hX, sub_div, div_self ha2.ne']
    have hX2 : (|β| - b0) ^ 2 * (9 / 4) / aLJ ^ 2 ≤ X ^ 2 := by
      have h4 : 3 / 2 * aLJ ≤ |β| + b0 := by linarith
      have h5 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3 / 2 * aLJ) h4 2
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (|β| - b0))
      have e1 : (|β| - b0) ^ 2 * (9 / 4) / aLJ ^ 2 =
          (|β| - b0) ^ 2 * (3 / 2 * aLJ) ^ 2 / (aLJ ^ 2) ^ 2 := by field_simp; ring
      have e2 : X ^ 2 = (|β| - b0) ^ 2 * (|β| + b0) ^ 2 / (aLJ ^ 2) ^ 2 := by
        rw [hXb, div_pow, mul_pow]
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h6 (by positivity)
    have hexp : -γ * (X ^ 2 + Y ^ 2) ≤
        -c1 * (α - d / 2) ^ 2 + -c2 * (|β| - b0) ^ 2 := by
      have e1 : c1 * (α - d / 2) ^ 2 = γ / 4 * (X - Y) ^ 2 := by
        rw [hXY, hc1]; field_simp; ring
      have e2 : c2 * (|β| - b0) ^ 2 ≤ γ / 2 * X ^ 2 := by
        have h8 := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ γ / 2 by positivity)
        have e3 : γ / 2 * ((|β| - b0) ^ 2 * (9 / 4) / aLJ ^ 2) =
            9 / 8 * (c2 * (|β| - b0) ^ 2) := by rw [hc2]; field_simp; ring
        rw [e3] at h8
        have : 0 ≤ c2 * (|β| - b0) ^ 2 := by positivity
        linarith
      have e4 := mul_le_mul_of_nonneg_left (show (X - Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) from
        le_of_sub_nonneg ((sq_nonneg (X + Y)).trans_eq (by ring))) (show 0 ≤ γ / 4 by positivity)
      have e5 : 0 ≤ γ / 2 * Y ^ 2 := by positivity
      linarith
    refine h3.trans ?_
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)).trans ?_
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    simp only [hk]
    rw [← hbdef]
    rcases le_total 0 β with s | s
    · rw [abs_of_nonneg s]; exact le_self_add
    · rw [abs_of_nonpos s, show -c2 * (-β - b0) ^ 2 = -c2 * (β - -b0) ^ 2 by ring]
      exact le_add_self
  have hkm : Measurable fun q : ℝ × ℝ => g q.1 * k q.1 q.2 := by
    simp only [hg, hk, hβ0]
    fun_prop
  have hinner : ∀ α, ∫⁻ β, k α β = ENNReal.ofReal (√(π / c2)) + ENNReal.ofReal (√(π / c2)) := by
    intro α
    simp only [hk]
    rw [lintegral_add_left (by fun_prop), lintegral_gauss hc20, lintegral_gauss hc20]
  calc ∫⁻ q : ℝ × ℝ, F q ≤ ∫⁻ q : ℝ × ℝ, g q.1 * k q.1 q.2 := lintegral_mono key
    _ = ∫⁻ α, ∫⁻ β, g α * k α β := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hkm.aemeasurable]
    _ = ∫⁻ α, g α * (ENNReal.ofReal (√(π / c2)) + ENNReal.ofReal (√(π / c2))) := by
        refine lintegral_congr fun α => ?_
        rw [lintegral_const_mul _ (by simp only [hk]; fun_prop), hinner]
    _ = ENNReal.ofReal (√(π / c1)) *
          (ENNReal.ofReal (√(π / c2)) + ENNReal.ofReal (√(π / c2))) := by
        rw [lintegral_mul_const _ (by simp only [hg]; fun_prop)]
        congr 1
        exact lintegral_gauss hc10 _
    _ ≤ ENNReal.ofReal (8 * π * aLJ ^ 2 / γ) := by
        rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have s1 : √(π / c1) ≤ √(π / c2) * 2 := by
          have h : π / c1 ≤ π / c2 * 2 ^ 2 := by
            have e : π / c1 = π / c2 * (aLJ ^ 2 / d ^ 2) := by
              rw [hc1, hc2]; field_simp
            rw [e]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have := Real.sqrt_le_sqrt h
          rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at this
        have s2 : √(π / c2) * √(π / c2) = π / c2 := Real.mul_self_sqrt (by positivity)
        have s3 : π / c2 = π * aLJ ^ 2 / γ := by rw [hc2]; field_simp
        have s4 := mul_le_mul_of_nonneg_right s1
          (add_nonneg (Real.sqrt_nonneg (π / c2)) (Real.sqrt_nonneg (π / c2)))
        have s5 : √(π / c2) * 2 * (√(π / c2) + √(π / c2)) = 4 * (π / c2) := by
          linear_combination (4 : ℝ) * s2
        rw [s5] at s4
        refine s4.trans ?_
        rw [s3]
        have : 0 ≤ π * aLJ ^ 2 / γ := by positivity
        have e : 8 * π * aLJ ^ 2 / γ = 8 * (π * aLJ ^ 2 / γ) := by ring
        rw [e]; linarith

/-- Uniform bound for the volume of a point attached to an edge. -/
lemma lintegral_tri {γ τ : ℝ} (hγ : 0 < γ) (hτ1 : τ ≤ 1 / 20) (u v : Plane) :
    ∫⁻ p : Plane, tri γ τ p u v ≤ ENNReal.ofReal (8 * π * aLJ ^ 2 / γ) := by
  have ha := aLJ_pos
  by_cases huv : |sq u v - 1| ≤ τ
  swap
  · have : ∀ p, tri γ τ p u v = 0 := fun p => by
      unfold tri; rw [if_neg (fun h => huv h.1)]
    simp [this]
  set d := ‖v - u‖ with hd
  set e1 : Plane := !₂[d, 0] with he1
  have hn : ‖v - u‖ = ‖e1‖ := by
    have : ‖e1‖ ^ 2 = d ^ 2 := by
      rw [norm_sq_coord]; simp [he1]
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this).symm
  set R : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ (v - u - e1))ᗮ.reflection with hR
  have hRv : R (v - u) = e1 := Submodule.reflection_sub hn
  -- change of variables `p = u + R⁻¹ z`
  have h1 : ∫⁻ p : Plane, tri γ τ p u v = ∫⁻ z : Plane, tri γ τ (u + R.symm z) u v := by
    rw [← lintegral_add_left_eq_self (fun p => tri γ τ p u v) u]
    exact (R.symm.measurePreserving.lintegral_comp
      (measurable_tri γ τ (measurable_const_add u) measurable_const measurable_const)).symm
  rw [h1]
  -- coordinates
  set c : ℝ × ℝ → Plane := fun q => !₂[q.1, q.2] with hc
  have hcm : MeasurePreserving (fun z : Plane => (z 0, z 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hcc : Measurable c := by
    refine Continuous.measurable ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => tri γ τ (u + R.symm (c q)) u v with hF
  have hFm : Measurable F := by
    refine measurable_tri γ τ (measurable_const.add ?_) measurable_const measurable_const
    exact R.symm.continuous.measurable.comp hcc
  have h2 : ∫⁻ z : Plane, tri γ τ (u + R.symm z) u v = ∫⁻ q : ℝ × ℝ, F q := by
    rw [← hcm.lintegral_comp hFm]
    refine lintegral_congr fun z => ?_
    have : c (z 0, z 1) = z := by
      ext i; fin_cases i <;> simp [hc]
    simp only [hF, this]
  rw [h2]
  have hsqp : ∀ q : ℝ × ℝ, sq (u + R.symm (c q)) u = (q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2 ∧
      sq (u + R.symm (c q)) v = ((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2 := by
    intro q
    unfold sq
    constructor
    · rw [add_sub_cancel_left, R.symm.norm_map, norm_sq_coord]
      simp [hc]
    · have e : u + R.symm (c q) - v = R.symm (c q - e1) := by
        have : R.symm e1 = v - u := by rw [← hRv, R.symm_apply_apply]
        rw [map_sub, this]; abel
      rw [e, R.symm.norm_map, norm_sq_coord]
      simp [hc, he1]
  refine lintegral_tri_model (d := d) hγ hτ1 (norm_nonneg _) ?_ F (fun q hq => ?_) hFm
  · have : sq u v = d ^ 2 / aLJ ^ 2 := by
      unfold sq; rw [norm_sub_rev]
    rwa [← this]
  · obtain ⟨e2, e3⟩ := hsqp q
    have hq' : |sq u v - 1| ≤ τ ∧ |sq (u + R.symm (c q)) u - 1| ≤ τ ∧
        |sq (u + R.symm (c q)) v - 1| ≤ τ := by
      by_contra h
      exact hq (by simp only [hF]; unfold tri; rw [if_neg h])
    have hval : F q = ENNReal.ofReal (Real.exp (-γ * ((sq (u + R.symm (c q)) u - 1) ^ 2 +
        (sq (u + R.symm (c q)) v - 1) ^ 2))) := by
      simp only [hF]; unfold tri; rw [if_pos hq']
    rw [e2, e3] at hq' hval
    exact ⟨hq'.2.1, hq'.2.2, hval.le⟩

end LJ.Local
