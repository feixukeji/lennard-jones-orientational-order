import LJLocal.Tri
import LJLocal.Const
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The one-bond and two-bond integrals of Lemma 9.2, with the constants of the paper

`V₁ = π a² √(π/γ)` for a point attached by one bond, `V₂ = 2π a² / (3.394 γ)` for a point attached
by two bonds.  The second uses the squared distances as coordinates; their Jacobian is
`4 d |q₂| / a⁴ = 2 √H / a² ≥ 3.394 / a²`.
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

lemma coord_measurePreserving :
    MeasurePreserving (fun z : Plane => (z 0, z 1)) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

open Classical in
/-- Gaussian weight of a point `p` attached to `u`. -/
noncomputable def bnd (γ τ : ℝ) (p u : Plane) : ℝ≥0∞ :=
  if |sq p u - 1| ≤ τ then ENNReal.ofReal (Real.exp (-γ * (sq p u - 1) ^ 2)) else 0

lemma measurable_sq {α : Type*} [MeasurableSpace α] {f g : α → Plane} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => sq (f a) (g a) :=
  ((hf.sub hg).norm.pow_const 2).div_const _

lemma measurable_bnd {α : Type*} [MeasurableSpace α] (γ τ : ℝ) {p u : α → Plane}
    (hp : Measurable p) (hu : Measurable u) : Measurable fun a => bnd γ τ (p a) (u a) := by
  unfold bnd
  classical
  refine Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
    ((measurable_sq hp hu).sub_const 1)) measurable_const) ?_ measurable_const
  exact (Real.measurable_exp.comp
    (((measurable_sq hp hu).sub_const 1).pow_const 2 |>.const_mul (-γ))).ennreal_ofReal

/-- The radial integral. -/
lemma lintegral_radial {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal
      (Real.exp (-γ * (r ^ 2 / aLJ ^ 2 - 1) ^ 2)) ≤
        ENNReal.ofReal (aLJ ^ 2 / 2 * √(π / γ)) := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  set G : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-γ * (s - 1) ^ 2)) with hG
  have hinj : InjOn (fun r : ℝ => r ^ 2 / aLJ ^ 2) (Ioi 0) := by
    intro r hr s hs h
    have h1 : r ^ 2 = s ^ 2 := by
      have := congrArg (· * aLJ ^ 2) h
      simpa [ha2.ne'] using this
    exact (pow_left_inj₀ (le_of_lt hr) (le_of_lt hs) two_ne_zero).mp h1
  have hder : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => r ^ 2 / aLJ ^ 2)
      (2 * r / aLJ ^ 2) (Ioi 0) r := fun r _ => by
    have := ((hasDerivAt_pow 2 r).div_const (aLJ ^ 2)).hasDerivWithinAt (s := Ioi 0)
    simpa using this
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj G
  have h2 : ∫⁻ s in (fun r : ℝ => r ^ 2 / aLJ ^ 2) '' Ioi 0, G s ≤ ENNReal.ofReal (√(π / γ)) :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_gauss hγ 1).le
  rw [h1] at h2
  have h3 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * G (r ^ 2 / aLJ ^ 2) =
      ENNReal.ofReal (aLJ ^ 2 / 2) * (ENNReal.ofReal |2 * r / aLJ ^ 2| * G (r ^ 2 / aLJ ^ 2)) := by
    intro r hr
    have hr : 0 < r := hr
    have e : ENNReal.ofReal r = ENNReal.ofReal (aLJ ^ 2 / 2) * ENNReal.ofReal |2 * r / aLJ ^ 2| := by
      rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity)]
      congr 1
      field_simp
    rw [e, mul_assoc]
  have hGm : Measurable G := by simp only [hG]; fun_prop
  calc _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (aLJ ^ 2 / 2) *
        (ENNReal.ofReal |2 * r / aLJ ^ 2| * G (r ^ 2 / aLJ ^ 2)) :=
        setLIntegral_congr_fun measurableSet_Ioi h3
    _ = ENNReal.ofReal (aLJ ^ 2 / 2) * ∫⁻ r in Ioi (0 : ℝ),
        (ENNReal.ofReal |2 * r / aLJ ^ 2| * G (r ^ 2 / aLJ ^ 2)) := by
        refine lintegral_const_mul _ (Measurable.mul ?_ (hGm.comp (by fun_prop)))
        exact (continuous_abs.measurable.comp (by fun_prop)).ennreal_ofReal
    _ ≤ ENNReal.ofReal (aLJ ^ 2 / 2) * ENNReal.ofReal (√(π / γ)) := mul_le_mul_right h2 _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- `V₁`. -/
theorem lintegral_bnd {γ τ : ℝ} (hγ : 0 < γ) (u : Plane) :
    ∫⁻ p : Plane, bnd γ τ p u ≤ ENNReal.ofReal (π * aLJ ^ 2 * √(π / γ)) := by
  have hpi := Real.pi_pos
  set g : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (-γ * ((q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1) ^ 2)) with hg
  have hgm : Measurable g := by simp only [hg]; fun_prop
  have h1 : ∫⁻ p : Plane, bnd γ τ p u ≤ ∫⁻ q : ℝ × ℝ, g q := by
    rw [← coord_measurePreserving.lintegral_comp hgm,
      ← lintegral_sub_right_eq_self (fun z : Plane => g (z 0, z 1)) u]
    refine lintegral_mono fun p => ?_
    unfold bnd
    split
    · simp only [hg]
      rw [← norm_sq_coord]; exact le_rfl
    · exact zero_le
  refine h1.trans ?_
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
  have h2 : ∀ p : ℝ × ℝ, ENNReal.ofReal p.1 • g (polarCoord.symm p) =
      (ENNReal.ofReal p.1 * ENNReal.ofReal (Real.exp (-γ * (p.1 ^ 2 / aLJ ^ 2 - 1) ^ 2))) * 1 := by
    intro p
    rw [mul_one, smul_eq_mul]
    have e : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    simp only [hg, polarCoord_symm_apply, e]
  simp only [h2]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal r *
      ENNReal.ofReal (Real.exp (-γ * (r ^ 2 / aLJ ^ 2 - 1) ^ 2))) (g := fun _ : ℝ => (1 : ℝ≥0∞))
      (by fun_prop) aemeasurable_const, lintegral_one, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  refine (mul_le_mul_left (lintegral_radial hγ) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### Two bonds -/

/-- The squared distances to `(0,0)` and `(d,0)` as coordinates. -/
noncomputable def sqMap (d : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1, ((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1)

noncomputable def sqMap' (d : ℝ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![2 * q.1 / aLJ ^ 2, 2 * q.2 / aLJ ^ 2;
      2 * (q.1 - d) / aLJ ^ 2, 2 * q.2 / aLJ ^ 2]).toContinuousLinearMap

lemma det_sqMap' (d : ℝ) (q : ℝ × ℝ) : (sqMap' d q).det = 4 * d * q.2 / aLJ ^ 4 := by
  unfold sqMap'
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have := aLJ_pos.ne'
  field_simp
  ring

lemma hasFDerivAt_sqMap (d : ℝ) (q : ℝ × ℝ) : HasFDerivAt (sqMap d) (sqMap' d q) q := by
  have h1 : ∀ c : ℝ, HasFDerivAt (fun q : ℝ × ℝ => ((q.1 - c) ^ 2 + q.2 ^ 2) / aLJ ^ 2 - 1)
      ((2 * (q.1 - c) / aLJ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * q.2 / aLJ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro c
    have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const c).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2)).mul_const (aLJ ^ 2)⁻¹ |>.sub_const 1
    refine h.congr_fderiv ?_
    ext <;> simp <;> ring
  have h2 := h1 0
  simp only [sub_zero] at h2
  unfold sqMap'
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact h2.prodMk (h1 d)

lemma lintegral_gauss2 {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.exp (-γ * (q.1 ^ 2 + q.2 ^ 2))) =
      ENNReal.ofReal (π / γ) := by
  have e : ∀ q : ℝ × ℝ, ENNReal.ofReal (Real.exp (-γ * (q.1 ^ 2 + q.2 ^ 2))) =
      ENNReal.ofReal (Real.exp (-γ * (q.1 - 0) ^ 2)) *
        ENNReal.ofReal (Real.exp (-γ * (q.2 - 0) ^ 2)) := by
    intro q
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  simp only [e]
  rw [Measure.volume_eq_prod, lintegral_prod_mul
      (f := fun r : ℝ => ENNReal.ofReal (Real.exp (-γ * (r - 0) ^ 2)))
      (g := fun r : ℝ => ENNReal.ofReal (Real.exp (-γ * (r - 0) ^ 2))) (by fun_prop) (by fun_prop),
    lintegral_gauss hγ, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.mul_self_sqrt (div_pos Real.pi_pos hγ).le]

lemma heron_lower {s0 s1 s2 : ℝ} (h0 : 49 / 50 ≤ s0 ∧ s0 ≤ 51 / 50)
    (h1 : 49 / 50 ≤ s1 ∧ s1 ≤ 51 / 50) (h2 : 49 / 50 ≤ s2 ∧ s2 ≤ 51 / 50) :
    3 * (49 / 50) ^ 2 ≤ 2 * (s0 * s1 + s0 * s2 + s1 * s2) - s0 ^ 2 - s1 ^ 2 - s2 ^ 2 := by
  obtain ⟨a0, b0⟩ := h0
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  have m01 := mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr a1)
  have m02 := mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr a2)
  have m12 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr a2)
  have n0 := mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr b0)
  have n1 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1)
  have n2 := mul_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr b2)
  nlinarith

/-- The model integral with the constant `2π / 3.394`. -/
lemma lintegral_two_bonds {γ d : ℝ} (hγ : 0 < γ) (hd0 : 0 ≤ d)
    (hd : |d ^ 2 / aLJ ^ 2 - 1| ≤ 1 / 50) (F : ℝ × ℝ → ℝ≥0∞) (hFm : Measurable F)
    (hF : ∀ q : ℝ × ℝ, F q ≠ 0 → |(sqMap d q).1| ≤ 1 / 50 ∧ |(sqMap d q).2| ≤ 1 / 50 ∧
      F q ≤ ENNReal.ofReal (Real.exp (-γ * ((sqMap d q).1 ^ 2 + (sqMap d q).2 ^ 2)))) :
    ∫⁻ q : ℝ × ℝ, F q ≤ ENNReal.ofReal (2 * π * aLJ ^ 2 / (3.394 * γ)) := by
  have hpi := Real.pi_pos
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  set G : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-γ * (q.1 ^ 2 + q.2 ^ 2))) with hG
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have hdpos : 0 < d := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h] at d1; norm_num at d1
    · exact h
  -- the Jacobian
  have hjac : ∀ q, F q ≠ 0 → 3.394 / aLJ ^ 2 ≤ |(sqMap' d q).det| := by
    intro q hq
    obtain ⟨h1, h2, _⟩ := hF q hq
    obtain ⟨u1, u2⟩ := abs_le.mp h1
    obtain ⟨v1, v2⟩ := abs_le.mp h2
    simp only [sqMap] at u1 u2 v1 v2
    have hH := heron_lower (s0 := d ^ 2 / aLJ ^ 2) (s1 := (q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2)
      (s2 := ((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [det_sqMap']
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [sq_abs]
    have e : (4 * d * q.2 / aLJ ^ 4) ^ 2 = 4 / (aLJ ^ 2) ^ 2 *
        (2 * (d ^ 2 / aLJ ^ 2 * ((q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2) +
          d ^ 2 / aLJ ^ 2 * (((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2) +
          (q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2 * (((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2)) -
          (d ^ 2 / aLJ ^ 2) ^ 2 - ((q.1 ^ 2 + q.2 ^ 2) / aLJ ^ 2) ^ 2 -
          (((q.1 - d) ^ 2 + q.2 ^ 2) / aLJ ^ 2) ^ 2) := by
      field_simp
      ring
    rw [e, div_pow, div_eq_mul_inv _ ((aLJ ^ 2) ^ 2), div_eq_mul_inv 4 ((aLJ ^ 2) ^ 2)]
    have h3 : 0 < ((aLJ ^ 2) ^ 2)⁻¹ := by positivity
    have h4 := mul_le_mul_of_nonneg_left hH (show 0 ≤ 4 * ((aLJ ^ 2) ^ 2)⁻¹ by positivity)
    refine le_trans ?_ h4
    have h5 := mul_le_mul_of_nonneg_right (show (3.394 : ℝ) ^ 2 ≤ 4 * (3 * (49 / 50) ^ 2) by
      norm_num) h3.le
    linarith
  -- one half plane
  have half : ∀ s : Set (ℝ × ℝ), MeasurableSet s → (∀ q ∈ s, F q ≠ 0) → InjOn (sqMap d) s →
      ∫⁻ q in s, F q ≤ ENNReal.ofReal (aLJ ^ 2 / 3.394 * (π / γ)) := by
    intro s hs hs0 hinj
    have hc : 0 < aLJ ^ 2 / 3.394 := by positivity
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun q _ => (hasFDerivAt_sqMap d q).hasFDerivWithinAt) hinj G
    have h2 : ∀ q ∈ s, F q ≤ ENNReal.ofReal (aLJ ^ 2 / 3.394) *
        (ENNReal.ofReal |(sqMap' d q).det| * G (sqMap d q)) := by
      intro q hq
      have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (aLJ ^ 2 / 3.394) *
          ENNReal.ofReal |(sqMap' d q).det| := by
        rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left (hjac q (hs0 q hq)) hc.le
        refine le_trans (le_of_eq ?_) this
        field_simp
      rw [← mul_assoc]
      refine (hF q (hs0 q hq)).2.2.trans ?_
      exact le_trans (le_of_eq (one_mul _).symm) (mul_le_mul_left h3 _)
    refine (setLIntegral_mono' hs h2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h1,
      ENNReal.ofReal_mul (show 0 ≤ aLJ ^ 2 / 3.394 by positivity)]
    refine mul_le_mul_right ?_ _
    exact (setLIntegral_le_lintegral _ _).trans (lintegral_gauss2 hγ).le
  have hinj : ∀ q q' : ℝ × ℝ, sqMap d q = sqMap d q' → q.1 = q'.1 ∧ q.2 ^ 2 = q'.2 ^ 2 := by
    intro q q' h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [sqMap, sub_left_inj, div_left_inj' ha2.ne'] at e1 e2
    have h3 : d * q.1 = d * q'.1 := by linarith
    have h4 := mul_left_cancel₀ hdpos.ne' h3
    refine ⟨h4, ?_⟩
    rw [h4] at e1; linarith
  set sp : Set (ℝ × ℝ) := {q | 0 < q.2} ∩ {q | F q ≠ 0} with hsp
  set sm : Set (ℝ × ℝ) := {q | q.2 < 0} ∩ {q | F q ≠ 0} with hsm
  have hF0 : MeasurableSet {q | F q ≠ 0} := (hFm (measurableSet_singleton 0)).compl
  have mp : MeasurableSet sp := (measurableSet_lt measurable_const measurable_snd).inter hF0
  have mm : MeasurableSet sm := (measurableSet_lt measurable_snd measurable_const).inter hF0
  have b1 := half sp mp (fun q hq => hq.2) (fun q hq q' hq' h => by
    obtain ⟨h1, h2⟩ := hinj q q' h
    exact Prod.ext h1 ((pow_left_inj₀ (le_of_lt hq.1) (le_of_lt hq'.1) two_ne_zero).mp h2))
  have b2 := half sm mm (fun q hq => hq.2) (fun q hq q' hq' h => by
    obtain ⟨h1, h2⟩ := hinj q q' h
    have hq1 : q.2 < 0 := hq.1
    have hq2 : q'.2 < 0 := hq'.1
    refine Prod.ext h1 (neg_injective ((pow_left_inj₀ (n := 2) (by linarith) (by linarith)
      two_ne_zero).mp ?_))
    rw [neg_sq, neg_sq, h2])
  have hle : ∀ q, F q ≤ sp.indicator F q + sm.indicator F q := by
    intro q
    by_cases hq : F q = 0
    · rw [hq]; exact zero_le
    rcases lt_trichotomy q.2 0 with h | h | h
    · rw [Set.indicator_of_mem (show q ∈ sm from ⟨h, hq⟩)]; exact le_add_self
    · exfalso
      have := hjac q hq
      rw [det_sqMap', h, mul_zero, zero_div, abs_zero] at this
      exact absurd this (not_le.mpr (by positivity))
    · rw [Set.indicator_of_mem (show q ∈ sp from ⟨h, hq⟩)]; exact le_self_add
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_add_left (hFm.indicator mp), lintegral_indicator mp, lintegral_indicator mm]
  refine (add_le_add b1 b2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-- `V₂`. -/
theorem lintegral_tri_exact {γ : ℝ} (hγ : 0 < γ) (u v : Plane) :
    ∫⁻ p : Plane, tri γ (1 / 50) p u v ≤ ENNReal.ofReal (2 * π * aLJ ^ 2 / (3.394 * γ)) := by
  by_cases huv : |sq u v - 1| ≤ 1 / 50
  swap
  · have : ∀ p, tri γ (1 / 50) p u v = 0 := fun p => by
      unfold tri; rw [if_neg (fun h => huv h.1)]
    simp only [this, lintegral_zero]
    exact zero_le
  set d := ‖v - u‖ with hd
  set e1 : Plane := !₂[d, 0] with he1
  have hn : ‖v - u‖ = ‖e1‖ := by
    have : ‖e1‖ ^ 2 = d ^ 2 := by
      rw [norm_sq_coord]; simp [he1]
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this).symm
  set R : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ (v - u - e1))ᗮ.reflection with hR
  have hRv : R (v - u) = e1 := Submodule.reflection_sub hn
  have h1 : ∫⁻ p : Plane, tri γ (1 / 50) p u v =
      ∫⁻ z : Plane, tri γ (1 / 50) (u + R.symm z) u v := by
    rw [← lintegral_add_left_eq_self (fun p => tri γ (1 / 50) p u v) u]
    exact (R.symm.measurePreserving.lintegral_comp
      (measurable_tri γ _ (measurable_const_add u) measurable_const measurable_const)).symm
  rw [h1]
  set c : ℝ × ℝ → Plane := fun q => !₂[q.1, q.2] with hc
  have hcc : Measurable c := by
    refine Continuous.measurable ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => tri γ (1 / 50) (u + R.symm (c q)) u v with hF
  have hFm : Measurable F := by
    refine measurable_tri γ _ (measurable_const.add ?_) measurable_const measurable_const
    exact R.symm.continuous.measurable.comp hcc
  have h2 : ∫⁻ z : Plane, tri γ (1 / 50) (u + R.symm z) u v = ∫⁻ q : ℝ × ℝ, F q := by
    rw [← coord_measurePreserving.lintegral_comp hFm]
    refine lintegral_congr fun z => ?_
    have : c (z 0, z 1) = z := by
      ext i; fin_cases i <;> simp [hc]
    simp only [hF, this]
  rw [h2]
  have hsqp : ∀ q : ℝ × ℝ, sq (u + R.symm (c q)) u - 1 = (sqMap d q).1 ∧
      sq (u + R.symm (c q)) v - 1 = (sqMap d q).2 := by
    intro q
    unfold sq sqMap
    constructor
    · rw [add_sub_cancel_left, R.symm.norm_map, norm_sq_coord]
      simp [hc]
    · have e : u + R.symm (c q) - v = R.symm (c q - e1) := by
        have : R.symm e1 = v - u := by rw [← hRv, R.symm_apply_apply]
        rw [map_sub, this]; abel
      rw [e, R.symm.norm_map, norm_sq_coord]
      simp [hc, he1]
  refine lintegral_two_bonds (d := d) hγ (norm_nonneg _) ?_ F hFm fun q hq => ?_
  · have : sq u v = d ^ 2 / aLJ ^ 2 := by
      unfold sq; rw [norm_sub_rev]
    rwa [← this]
  · obtain ⟨e2, e3⟩ := hsqp q
    have hq' : |sq u v - 1| ≤ 1 / 50 ∧ |sq (u + R.symm (c q)) u - 1| ≤ 1 / 50 ∧
        |sq (u + R.symm (c q)) v - 1| ≤ 1 / 50 := by
      by_contra h
      exact hq (by simp only [hF]; unfold tri; rw [if_neg h])
    have hval : F q = ENNReal.ofReal (Real.exp (-γ * ((sq (u + R.symm (c q)) u - 1) ^ 2 +
        (sq (u + R.symm (c q)) v - 1) ^ 2))) := by
      simp only [hF]; unfold tri; rw [if_pos hq']
    rw [e2, e3] at hq' hval
    exact ⟨hq'.2.1, hq'.2.2, hval.le⟩

end LJ.Local
