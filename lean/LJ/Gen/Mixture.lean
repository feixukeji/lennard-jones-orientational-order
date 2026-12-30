import LJ.Gen.Rad

/-!
# Mixtures of the one-parameter family of minorants

For a weight `ρ` the function `H = ∫ W(σ) f_σ dσ`, with `f_σ` the sharp minorant of `φ_σ`, is a
sharp minorant of `v(s) = ∫ ρ(u) e^{-us} du`.  Near `σ = 0` the profiles `f_σ` are not uniformly
integrable on the plane; there `f_σ` is replaced by `f_σ - φ_σ`, and the contribution of `φ_σ` is
computed by integration by parts.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node)
open LJCheck (tgJ dirA dirB HJ Sol dirFree)

/-- A measurable, uniformly bounded choice of the minorants `P σ` of `φ_σ`; `Q σ` is `P σ - φ_σ`
for `σ ≤ κ` and `P σ` for `σ > κ`. -/
structure IsFam (P Q : ℝ → RadialPair) (C : ℝ) : Prop where
  pos : 0 < C
  pair : ∀ σ, 0 < σ → IsTauPair σ (P σ)
  f_small : ∀ σ, 0 < σ → σ ≤ kappa → ∀ s, (P σ).f s = phi σ s + (Q σ).f s
  g_small : ∀ σ, 0 < σ → σ ≤ kappa → ∀ s, (P σ).g s = phih σ s + (Q σ).g s
  large : ∀ σ, kappa < σ → Q σ = P σ
  f_le : ∀ σ, 0 < σ → ∀ s, 0 ≤ s → |(Q σ).f s| ≤ C * Real.exp (-(π * h) * s)
  g_le : ∀ σ, 0 < σ → ∀ s, 0 ≤ s → |(Q σ).g s| ≤ C * Real.exp (-(π * h) * s)
  f_meas : ∀ s, 0 ≤ s → Measurable fun σ : Ioi (0 : ℝ) => (Q σ.1).f s
  g_meas : ∀ s, 0 ≤ s → Measurable fun σ : Ioi (0 : ℝ) => (Q σ.1).g s
  sol : ∀ σ, kappa < σ → ∃ p q, Sol (fun k s => cDir σ * tgJ σ (dirA σ) (dirB σ) 0 k s)
    (fun i => cDir σ * dirFree σ i) 0 1 p q ∧
    (∀ s, (P σ).f s = Real.exp (-(π * h) * s) * HJ p q 0 s) ∧
    ∀ y, (P σ).g y = Real.exp (-(π * h) * y) * HJ q p 0 y

theorem exists_isFam : ∃ P Q C, IsFam P Q C := by
  classical
  obtain ⟨P, C, hC, h1, h2, h3, h4, h5, h6⟩ := exists_family
  set Q : ℝ → RadialPair := fun σ => if hσ : 0 < σ ∧ σ ≤ kappa then
    (P σ).addMul (expPair (-(Mt' σ / Mt σ ^ 2)) (-(1 / Mt σ)) hσ.1) (-1) else P σ with hQ
  have qf : ∀ σ, 0 < σ → σ ≤ kappa → ∀ s, (Q σ).f s = (P σ).f s - phi σ s := by
    intro σ h0 hk s
    rw [hQ]; dsimp only
    rw [dif_pos ⟨h0, hk⟩]
    change (P σ).f s + (-1) * phi σ s = _
    ring
  have qg : ∀ σ, 0 < σ → σ ≤ kappa → ∀ s, (Q σ).g s = (P σ).g s - phih σ s := by
    intro σ h0 hk s
    rw [hQ]; dsimp only
    rw [dif_pos ⟨h0, hk⟩]
    change (P σ).g s + (-1) * phih σ s = _
    ring
  have ql : ∀ σ, kappa < σ → Q σ = P σ := by
    intro σ hk
    rw [hQ]; dsimp only
    rw [dif_neg fun h => absurd h.2 (not_le.mpr hk)]
  have hcase : MeasurableSet {σ : Ioi (0 : ℝ) | σ.1 ≤ kappa} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hpos : ∀ σ : Ioi (0 : ℝ), 0 < σ.1 := fun σ => σ.2
  refine ⟨P, Q, C, hC, h1, fun σ h0 hk s => ?_, fun σ h0 hk s => ?_, ql, fun σ h0 s hs => ?_,
    fun σ h0 s hs => ?_, fun s hs => ?_, fun s hs => ?_, h6⟩
  · rw [qf σ h0 hk]; ring
  · rw [qg σ h0 hk]; ring
  · rcases le_or_gt σ kappa with hk | hk
    · rw [qf σ h0 hk]; exact (h3 σ h0 hk s hs).1
    · rw [ql σ hk]; exact (h2 σ hk s hs).1
  · rcases le_or_gt σ kappa with hk | hk
    · rw [qg σ h0 hk]; exact (h3 σ h0 hk s hs).2
    · rw [ql σ hk]; exact (h2 σ hk s hs).2
  · have e : (fun σ : Ioi (0 : ℝ) => (Q σ.1).f s) = fun σ : Ioi (0 : ℝ) =>
        if σ.1 ≤ kappa then (P σ.1).f s - phi σ.1 s else (P σ.1).f s := by
      funext σ
      split
      · rename_i hk; exact qf σ.1 σ.2 hk s
      · rename_i hk; rw [ql σ.1 (not_le.mp hk)]
    rw [e]
    exact Measurable.ite hcase ((h4 s hs).sub (meas_phi measurable_subtype_coe hpos s)) (h4 s hs)
  · have e : (fun σ : Ioi (0 : ℝ) => (Q σ.1).g s) = fun σ : Ioi (0 : ℝ) =>
        if σ.1 ≤ kappa then (P σ.1).g s - phih σ.1 s else (P σ.1).g s := by
      funext σ
      split
      · rename_i hk; exact qg σ.1 σ.2 hk s
      · rename_i hk; rw [ql σ.1 (not_le.mp hk)]
    rw [e]
    exact Measurable.ite hcase ((h5 s hs).sub (meas_phih measurable_subtype_coe hpos s)) (h5 s hs)

lemma ah_pos : 0 < π * h := ah_bounds.1

lemma exp_ah_le_one {s : ℝ} (hs : 0 ≤ s) : Real.exp (-(π * h) * s) ≤ 1 := by
  rw [Real.exp_le_one_iff]; nlinarith [ah_pos]

/-- Integrability on the product of a function dominated by a product, for families given on
`(0, ∞)`. -/
lemma integrable_prod_fam {q : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {C : ℝ} (hW : IntegrableOn W (Ioi 0))
    (hm : ∀ s, 0 ≤ s → Measurable fun σ : Ioi (0 : ℝ) => q σ.1 s)
    (hc : ∀ σ, 0 < σ → Continuous fun x : Plane => q σ (b * ‖x‖ ^ 2))
    (hb : ∀ σ, 0 < σ → ∀ s, 0 ≤ s → |q σ s| ≤ C * Real.exp (-(π * h) * s)) :
    Integrable (fun z : ℝ × Plane => W z.1 * q z.1 (b * ‖z.2‖ ^ 2))
      ((volume.restrict (Ioi 0)).prod volume) := by
  classical
  set q' : Plane → ℝ → ℝ := fun x σ => if hσ : σ ∈ Ioi (0 : ℝ) then q σ (b * ‖x‖ ^ 2) else 0
    with hq'
  have m1 : ∀ x, StronglyMeasurable (q' x) := fun x =>
    (Measurable.dite (s := Ioi (0 : ℝ)) (f := fun σ => q σ.1 (b * ‖x‖ ^ 2)) (g := fun _ => 0)
      (hm _ (arg_nonneg x)) measurable_const measurableSet_Ioi).stronglyMeasurable
  have m2 : ∀ σ, Continuous fun x => q' x σ := fun σ => by
    by_cases hσ : σ ∈ Ioi (0 : ℝ)
    · simp only [hq', dif_pos hσ]; exact hc σ hσ
    · simp only [hq', dif_neg hσ]; exact continuous_const
  have m3 := (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable m2 m1).comp_measurable
    (measurable_swap (α := ℝ) (β := Plane))
  have hg : Integrable fun x : Plane => C * Real.exp (-(π * h * b) * ‖x‖ ^ 2) :=
    (integrable_gaussian_plane (mul_pos ah_pos b_pos)).const_mul C
  have h1 : Integrable (fun z : ℝ × Plane => W z.1 * q' z.2 z.1)
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine (hW.mul_prod hg).mono (hW.aestronglyMeasurable.comp_fst.mul m3.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [hq']; dsimp only
    split
    · rename_i hσ
      refine (hb _ hσ _ (arg_nonneg z.2)).trans ((le_abs_self _).trans (le_of_eq ?_))
      rw [Real.norm_eq_abs]; congr 3; ring
    · rw [norm_zero]; exact norm_nonneg _
  refine h1.congr ?_
  have h2 : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Plane)), z.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h2] with z hz
  rw [hq']; dsimp only
  rw [dif_pos hz]

namespace Weight

variable (w : Weight)

lemma int_W : IntegrableOn w.W (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi kappa_pos.le]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (g := fun _ => ∫ u in Ioi (0 : ℝ), |w.rho u * Mt u|)
      (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
    · exact (w.W_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun σ hσ => w.W_bound hσ.1.le)
  · obtain ⟨D, hD, hW⟩ := w.W_decay (ε := 1 / 2) (by norm_num) (by norm_num)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi kappa
      (by norm_num : (0 : ℝ) < 1 - 1 / 2)).const_mul D) ?_ ?_
    · exact (w.W_cont.mono (Ioi_subset_Ioi kappa_pos.le)).aestronglyMeasurable measurableSet_Ioi
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun σ hσ => hW σ (le_of_lt hσ))

lemma aesm_rho : AEStronglyMeasurable w.rho (volume.restrict (Ioc 0 kappa)) :=
  (w.cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc

lemma int_rho : IntegrableOn w.rho (Ioc 0 kappa) := by
  refine Integrable.mono' ((w.int_M.mono_set Ioc_subset_Ioi_self).norm.const_mul 3) w.aesm_rho ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
  have h1 := inv_Mt_small hu.1 hu.2
  have h2 := Mt_pos hu.1
  rw [inv_le_iff_one_le_mul₀ h2] at h1
  rw [norm_mul, Real.norm_of_nonneg h2.le]
  nlinarith [norm_nonneg (w.rho u)]

lemma int_div : IntegrableOn (fun u => w.rho u / u) (Ioc 0 kappa) := by
  refine Integrable.mono' (w.int_M.mono_set Ioc_subset_Ioi_self).norm
    (w.aesm_rho.mul (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
  have h1 := Mt_ge_small hu.1 hu.2
  have h2 := Mt_pos hu.1
  have hu0 := hu.1
  rw [div_le_iff₀ (by positivity)] at h1
  rw [norm_div, norm_mul, Real.norm_of_nonneg h2.le, Real.norm_of_nonneg hu0.le,
    div_le_iff₀ hu0, mul_assoc]
  refine le_mul_of_one_le_right (norm_nonneg _) ?_
  linarith [kappa_large]

/-- The slowly decaying part of the minorant. -/
noncomputable def Vl (s : ℝ) : ℝ :=
  (∫ u in Ioc 0 kappa, w.rho u * Real.exp (-u * s)) +
    w.W kappa / Mt kappa * Real.exp (-kappa * s)

/-- Its transform. -/
noncomputable def Vh (y : ℝ) : ℝ :=
  (∫ u in Ioc 0 kappa, w.rho u * (kappa / u * Real.exp (-(kappa ^ 2 / u) * y))) +
    w.W kappa / Mt kappa * Real.exp (-kappa * y)

lemma isRad_gauss {u : ℝ} (hu : 0 < u) : IsRad (fun s => Real.exp (-u * s))
    (fun y => kappa / u * Real.exp (-(kappa ^ 2 / u) * y)) := by
  refine (expPair 1 0 hu).isRad.congr (fun s _ => ?_) (fun s _ => ?_)
  · change ef u 1 0 s = _
    unfold ef; ring
  · change eg u 1 0 s = _
    unfold eg; ring

lemma isRad_V : IsRad w.Vl w.Vh := by
  have hk := kappa_pos
  have hb0 := b_pos
  have g1 : ∀ {c : ℝ}, 0 < c → Integrable (fun x : Plane => Real.exp (-c * (b * ‖x‖ ^ 2))) ∧
      ∫ x : Plane, Real.exp (-c * (b * ‖x‖ ^ 2)) = π / (c * b) := by
    intro c hc
    have e : ∀ x : Plane, Real.exp (-c * (b * ‖x‖ ^ 2)) = Real.exp (-(c * b) * ‖x‖ ^ 2) :=
      fun x => by congr 1; ring
    simp_rw [e]
    exact ⟨integrable_gaussian_plane (mul_pos hc hb0), integral_gaussian_plane (mul_pos hc hb0)⟩
  have hfst : ∀ {q : ℝ → Plane → ℝ}, Measurable (Function.uncurry q) →
      AEStronglyMeasurable (fun z : ℝ × Plane => w.rho z.1 * q z.1 z.2)
        ((volume.restrict (Ioc 0 kappa)).prod volume) := fun hq =>
    w.aesm_rho.comp_fst.mul hq.aestronglyMeasurable
  have h1 : IsRad (fun s => ∫ u in Ioc 0 kappa, w.rho u * Real.exp (-u * s))
      (fun y => ∫ u in Ioc 0 kappa, w.rho u *
        (kappa / u * Real.exp (-(kappa ^ 2 / u) * y))) := by
    refine IsRad.mix (μ := volume.restrict (Ioc 0 kappa))
      (f := fun u s => w.rho u * Real.exp (-u * s))
      (g := fun u y => w.rho u * (kappa / u * Real.exp (-(kappa ^ 2 / u) * y)))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu =>
        (isRad_gauss hu.1).smul (w.rho u))) ?_ ?_ (fun s _ => ?_) w.int_rho.norm (fun s hs => ?_)
    · refine (integrable_prod_iff (hfst (q := fun u x => Real.exp (-u * (b * ‖x‖ ^ 2))) ?_)).mpr
        ⟨?_, ?_⟩
      · exact (by fun_prop : Continuous fun z : ℝ × Plane =>
          Real.exp (-z.1 * (b * ‖z.2‖ ^ 2))).measurable
      · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu =>
          (g1 hu.1).1.const_mul (w.rho u))
      · refine (w.int_div.norm.mul_const (π / b)).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
        have hu0 := hu.1
        dsimp only
        simp_rw [norm_mul]
        rw [integral_const_mul]
        have e : ∀ x : Plane, ‖Real.exp (-u * (b * ‖x‖ ^ 2))‖ = Real.exp (-u * (b * ‖x‖ ^ 2)) :=
          fun x => Real.norm_of_nonneg (Real.exp_pos _).le
        simp_rw [e]
        rw [(g1 hu0).2, norm_div, Real.norm_of_nonneg hu0.le]
        field_simp
    · refine (integrable_prod_iff (hfst (q := fun u x =>
        kappa / u * Real.exp (-(kappa ^ 2 / u) * (b * ‖x‖ ^ 2))) ?_)).mpr ⟨?_, ?_⟩
      · unfold Function.uncurry
        fun_prop
      · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu =>
          ((g1 (div_pos (pow_pos hk 2) hu.1)).1.const_mul (kappa / u)).const_mul (w.rho u))
      · refine (w.int_rho.norm.mul_const (π / (kappa * b))).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
        have hu0 := hu.1
        dsimp only
        simp_rw [norm_mul]
        rw [integral_const_mul, integral_const_mul]
        have e : ∀ x : Plane, ‖Real.exp (-(kappa ^ 2 / u) * (b * ‖x‖ ^ 2))‖ =
            Real.exp (-(kappa ^ 2 / u) * (b * ‖x‖ ^ 2)) :=
          fun x => Real.norm_of_nonneg (Real.exp_pos _).le
        simp_rw [e]
        rw [(g1 (div_pos (pow_pos hk 2) hu0)).2, Real.norm_of_nonneg (div_pos hk hu0).le]
        field_simp
    · exact w.aesm_rho.mul (by fun_prop)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have hu0 := hu.1
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [Real.exp_le_one_iff]; nlinarith
  have h2 := (isRad_gauss hk).smul (w.W kappa / Mt kappa)
  refine h1.add (h2.congr (fun _ _ => rfl) (fun y _ => ?_))
  rw [div_self hk.ne', one_mul, show kappa ^ 2 / kappa = kappa by field_simp]

section mixture

variable {P Q : ℝ → RadialPair} {C : ℝ} (F : IsFam P Q C)

/-- The rapidly decaying part. -/
noncomputable def Rf (Q : ℝ → RadialPair) (s : ℝ) : ℝ := ∫ σ in Ioi 0, w.W σ * (Q σ).f s

/-- Its transform. -/
noncomputable def Rg (Q : ℝ → RadialPair) (y : ℝ) : ℝ := ∫ σ in Ioi 0, w.W σ * (Q σ).g y

/-- The minorant. -/
noncomputable def H (Q : ℝ → RadialPair) (s : ℝ) : ℝ := w.Vl s + w.Rf Q s

/-- The transform of the minorant. -/
noncomputable def G (Q : ℝ → RadialPair) (y : ℝ) : ℝ := w.Vh y + w.Rg Q y

include F

lemma fam_f_int {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (fun σ => w.W σ * (Q σ).f s) (Ioi 0) := by
  have m : AEStronglyMeasurable (fun σ => (Q σ).f s) (volume.restrict (Ioi 0)) :=
    ((aemeasurable_restrict_iff_comap_subtype measurableSet_Ioi).mpr
      (F.f_meas s hs).aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (w.int_W.norm.mul_const C) (w.int_W.aestronglyMeasurable.mul m) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((F.f_le σ hσ s hs).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right F.pos.le (exp_ah_le_one hs)

lemma fam_g_int {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (fun σ => w.W σ * (Q σ).g s) (Ioi 0) := by
  have m : AEStronglyMeasurable (fun σ => (Q σ).g s) (volume.restrict (Ioi 0)) :=
    ((aemeasurable_restrict_iff_comap_subtype measurableSet_Ioi).mpr
      (F.g_meas s hs).aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (w.int_W.norm.mul_const C) (w.int_W.aestronglyMeasurable.mul m) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((F.g_le σ hσ s hs).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right F.pos.le (exp_ah_le_one hs)

lemma isRad_R : IsRad (w.Rf Q) (w.Rg Q) := by
  refine IsRad.mix (μ := volume.restrict (Ioi 0)) (f := fun σ s => w.W σ * (Q σ).f s)
    (g := fun σ s => w.W σ * (Q σ).g s) (B := fun σ => ‖w.W σ‖ * C)
    (Eventually.of_forall fun σ => (Q σ).isRad.smul (w.W σ)) ?_ ?_
    (fun s hs => (w.fam_f_int F hs).aestronglyMeasurable) (w.int_W.norm.mul_const C)
    (fun s hs => ?_)
  · exact integrable_prod_fam w.int_W F.f_meas (fun σ _ => (Q σ).isRad.cont) F.f_le
  · refine integrable_prod_fam w.int_W F.g_meas (fun σ _ => ?_) F.g_le
    have h1 := (Q σ).continuous_fourier_fx
    rw [(Q σ).fourier_fx] at h1
    exact (Complex.continuous_re.comp h1).congr fun x => by simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((F.f_le σ hσ s hs).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right F.pos.le (exp_ah_le_one hs)

theorem isRad_H : IsRad (w.H Q) (w.G Q) := w.isRad_V.add (w.isRad_R F)

omit F in
lemma split_int {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) : ∫ σ in Ioi 0, f σ =
    (∫ σ in Ioc 0 kappa, f σ) + ∫ σ in Ioi kappa, f σ := by
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi kappa_pos.le)),
    Ioc_union_Ioi_eq_Ioi kappa_pos.le]

omit F in
lemma large_K {σ s : ℝ} (hσ : kappa ≤ σ) :
    |Real.exp (-σ * s) / Mt σ| ≤ Real.exp ((1 - s) * σ) := by
  have hσ0 := kappa_pos.trans_le hσ
  rw [abs_of_pos (div_pos (Real.exp_pos _) (Mt_pos hσ0)), div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (inv_Mt_large (kappa_large.trans hσ))
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

omit F in
lemma large_phi {σ s : ℝ} (hσ : kappa ≤ σ) (hs : 0 ≤ s) :
    |phi σ s| ≤ (s + 3) * Real.exp ((1 - s) * σ) := by
  have hσ0 := kappa_pos.trans_le hσ
  have hM := Mt_pos hσ0
  have h1 := Mt'_le_large (kappa_large.trans hσ)
  have h2 := large_K (s := s) hσ
  rw [abs_of_pos (div_pos (Real.exp_pos _) hM)] at h2
  have h3 : |s * Mt σ + Mt' σ| ≤ (s + 3) * Mt σ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hs hM.le)]; linarith
  rw [phi_eq hσ0, abs_mul, abs_div, abs_neg, abs_of_pos (Real.exp_pos _),
    abs_of_pos (pow_pos hM 2)]
  calc |s * Mt σ + Mt' σ| / Mt σ ^ 2 * Real.exp (-σ * s)
      ≤ (s + 3) * Mt σ / Mt σ ^ 2 * Real.exp (-σ * s) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 (by positivity)) (Real.exp_pos _).le
    _ = (s + 3) * (Real.exp (-σ * s) / Mt σ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)

omit F in
/-- The two integrations by parts for `e^{-σs} / M(σ)`. -/
lemma phi_parts {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun σ => w.W σ * phi σ s) (Ioc 0 kappa) ∧
    ∫ σ in Ioc 0 kappa, w.W σ * phi σ s = w.Vl s := by
  obtain ⟨D, hD, hφ⟩ := phi_bound_small
  have hl : Tendsto (fun σ => Real.exp (-σ * s) / Mt σ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_Mt
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (div_pos (Real.exp_pos _) (Mt_pos hσ)).le
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := hσ
      refine div_le_div_of_nonneg_right ?_ (Mt_pos hσ).le
      rw [Real.exp_le_one_iff]; nlinarith
  have hbd : ∀ σ, 0 < σ → σ ≤ kappa → |Real.exp (-σ * s) / Mt σ| ≤ 3 + D * (1 + s) ∧
      |phi σ s| ≤ 3 + D * (1 + s) := by
    intro σ h0 hk
    constructor
    · have h1 := inv_Mt_small h0 hk
      rw [abs_of_pos (div_pos (Real.exp_pos _) (Mt_pos h0)), div_eq_mul_inv]
      have h2 : Real.exp (-σ * s) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      have h3 := inv_pos.mpr (Mt_pos h0)
      have h4 : 0 ≤ D * (1 + s) := by positivity
      nlinarith
    · have := hφ σ h0 hk s hs
      linarith
  obtain ⟨i1, i2, e⟩ := w.ibp_left (K' := fun σ => phi σ s) (fun σ hσ => hasDerivAt_ratio hσ s)
    hl hbd
  refine ⟨i1, e.trans ?_⟩
  have e1 : ∫ σ in Ioc 0 kappa, w.rho σ * Mt σ * (Real.exp (-σ * s) / Mt σ) =
      ∫ u in Ioc 0 kappa, w.rho u * Real.exp (-u * s) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    have := (Mt_pos hσ.1).ne'
    field_simp
  rw [e1]
  unfold Vl
  ring

omit F in
lemma phi_parts_right {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun σ => w.W σ * phi σ s) (Ioi kappa) ∧
    w.Vl s + ∫ σ in Ioi kappa, w.W σ * phi σ s = ∫ u in Ioi 0, w.rho u * Real.exp (-u * s) := by
  have hd : 0 < min s 1 := lt_min hs one_pos
  have hex : ∀ σ, kappa ≤ σ → Real.exp ((1 - s) * σ) ≤ Real.exp ((1 - min s 1) * σ) := by
    intro σ hσ
    have := min_le_left s 1
    have hσ0 := kappa_pos.trans_le hσ
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hbd : ∀ σ, kappa ≤ σ → |Real.exp (-σ * s) / Mt σ| ≤
      (s + 3) * Real.exp ((1 - min s 1) * σ) ∧
      |phi σ s| ≤ (s + 3) * Real.exp ((1 - min s 1) * σ) := fun σ hσ =>
    ⟨(large_K hσ).trans ((hex σ hσ).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))),
      (large_phi hσ hs.le).trans (mul_le_mul_of_nonneg_left (hex σ hσ) (by linarith))⟩
  obtain ⟨i1, i2, e⟩ := w.ibp_right (K' := fun σ => phi σ s) (fun σ hσ => hasDerivAt_ratio hσ s)
    hd (min_le_right _ _) fun σ hσ => hbd σ hσ.le
  refine ⟨i1, ?_⟩
  rw [e, split_int (w.int_exp s hs)]
  have e1 : ∫ σ in Ioi kappa, w.rho σ * Mt σ * (Real.exp (-σ * s) / Mt σ) =
      ∫ u in Ioi kappa, w.rho u * Real.exp (-u * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have hσ0 : 0 < σ := kappa_pos.trans hσ
    have := (Mt_pos hσ0).ne'
    field_simp
  rw [e1]
  unfold Vl
  ring

/-- The gap between the potential and the minorant. -/
theorem gap {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun σ => w.W σ * (phi σ s - (P σ).f s)) (Ioi 0) ∧
    ∫ σ in Ioi 0, w.W σ * (phi σ s - (P σ).f s) =
      (∫ u in Ioi 0, w.rho u * Real.exp (-u * s)) - w.H Q s := by
  obtain ⟨j1, j2⟩ := w.phi_parts_right hs
  have q := w.fam_f_int F hs.le
  have q1 := q.mono_set (Ioc_subset_Ioi_self : Ioc 0 kappa ⊆ Ioi (0 : ℝ))
  have q2 := q.mono_set (Ioi_subset_Ioi kappa_pos.le)
  have e1 : EqOn (fun σ => -(w.W σ * (Q σ).f s)) (fun σ => w.W σ * (phi σ s - (P σ).f s))
      (Ioc 0 kappa) := fun σ hσ => by
    dsimp only; rw [F.f_small σ hσ.1 hσ.2]; ring
  have e2 : EqOn (fun σ => w.W σ * phi σ s - w.W σ * (Q σ).f s)
      (fun σ => w.W σ * (phi σ s - (P σ).f s)) (Ioi kappa) := fun σ hσ => by
    dsimp only; rw [F.large σ hσ]; ring
  have i1 : IntegrableOn (fun σ => w.W σ * (phi σ s - (P σ).f s)) (Ioc 0 kappa) :=
    IntegrableOn.congr_fun q1.neg e1 measurableSet_Ioc
  have i2 : IntegrableOn (fun σ => w.W σ * (phi σ s - (P σ).f s)) (Ioi kappa) :=
    IntegrableOn.congr_fun (j1.sub q2) e2 measurableSet_Ioi
  have i : IntegrableOn (fun σ => w.W σ * (phi σ s - (P σ).f s)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi kappa_pos.le]; exact i1.union i2
  refine ⟨i, ?_⟩
  rw [split_int i, ← setIntegral_congr_fun measurableSet_Ioc e1,
    ← setIntegral_congr_fun measurableSet_Ioi e2, integral_neg, integral_sub j1 q2, ← j2]
  unfold H Rf
  rw [split_int q]
  ring

omit F in
/-- Integration by parts for the transform. -/
lemma phih_parts {y k0 : ℝ} (hy : 0 ≤ y)
    (hl : Tendsto (fun σ => kappa / σ * Real.exp (-(kappa ^ 2 / σ) * y) / Mt σ) (𝓝[>] 0) (𝓝 k0)) :
    IntegrableOn (fun σ => w.W σ * phih σ y) (Ioc 0 kappa) ∧
    ∫ σ in Ioc 0 kappa, w.W σ * phih σ y = w.Vh y - w.W 0 * k0 := by
  have hk := kappa_pos
  obtain ⟨D, hD, hφ⟩ := phih_bound_small hy
  have hder : ∀ σ : ℝ, 0 < σ → HasDerivAt
      (fun σ => kappa / σ * Real.exp (-(kappa ^ 2 / σ) * y) / Mt σ) (phih σ y) σ := by
    intro σ hσ
    have a1 := (hasDerivAt_inv hσ.ne').const_mul kappa
    have a2 := (((hasDerivAt_inv hσ.ne').const_mul (kappa ^ 2)).fun_neg.mul_const y).exp
    have a3 := (a1.mul a2).div (hasDerivAt_Mt hσ) (Mt_pos hσ).ne'
    refine (a3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · have := (Mt_pos hσ).ne'
      unfold phih eg
      simp only [← div_eq_mul_inv, Pi.mul_apply]
      field_simp
      ring
    · simp only [div_eq_mul_inv, Pi.mul_apply, Pi.div_apply]
  have hbd : ∀ σ, 0 < σ → σ ≤ kappa →
      |kappa / σ * Real.exp (-(kappa ^ 2 / σ) * y) / Mt σ| ≤ 3 + D ∧ |phih σ y| ≤ 3 + D := by
    intro σ h0 hσ
    constructor
    · have h1 := Mt_ge_small h0 hσ
      have h2 : Real.exp (-(kappa ^ 2 / σ) * y) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]; positivity
      have h3 := Mt_pos h0
      rw [abs_of_nonneg (by positivity), div_le_iff₀ h3]
      have h4 : kappa / σ ≤ 3 * Mt σ := by
        have : kappa / σ = 3 * (kappa / (3 * σ)) := by field_simp
        rw [this]; linarith
      have h5 : 0 < kappa / σ := by positivity
      nlinarith
    · have := hφ σ h0 hσ
      linarith
  obtain ⟨i1, i2, e⟩ := w.ibp_left hder hl hbd
  refine ⟨i1, e.trans ?_⟩
  have e1 : ∫ σ in Ioc 0 kappa, w.rho σ * Mt σ *
      (kappa / σ * Real.exp (-(kappa ^ 2 / σ) * y) / Mt σ) =
      ∫ u in Ioc 0 kappa, w.rho u * (kappa / u * Real.exp (-(kappa ^ 2 / u) * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    have := (Mt_pos hσ.1).ne'
    field_simp
  rw [e1, div_self hk.ne', one_mul, show kappa ^ 2 / kappa = kappa by field_simp]
  unfold Vh
  ring

/-- The transform of the minorant as a mixture. -/
theorem transform {y k0 : ℝ} (hy : 0 ≤ y)
    (hl : Tendsto (fun σ => kappa / σ * Real.exp (-(kappa ^ 2 / σ) * y) / Mt σ) (𝓝[>] 0) (𝓝 k0)) :
    IntegrableOn (fun σ => w.W σ * (P σ).g y) (Ioi 0) ∧
    w.G Q y = w.W 0 * k0 + ∫ σ in Ioi 0, w.W σ * (P σ).g y := by
  obtain ⟨j1, j2⟩ := w.phih_parts hy hl
  have q := w.fam_g_int F hy
  have q1 := q.mono_set (Ioc_subset_Ioi_self : Ioc 0 kappa ⊆ Ioi (0 : ℝ))
  have q2 := q.mono_set (Ioi_subset_Ioi kappa_pos.le)
  have e1 : EqOn (fun σ => w.W σ * phih σ y + w.W σ * (Q σ).g y) (fun σ => w.W σ * (P σ).g y)
      (Ioc 0 kappa) := fun σ hσ => by
    dsimp only; rw [F.g_small σ hσ.1 hσ.2]; ring
  have e2 : EqOn (fun σ => w.W σ * (Q σ).g y) (fun σ => w.W σ * (P σ).g y) (Ioi kappa) :=
    fun σ hσ => by dsimp only; rw [F.large σ hσ]
  have i1 : IntegrableOn (fun σ => w.W σ * (P σ).g y) (Ioc 0 kappa) :=
    IntegrableOn.congr_fun (j1.add q1) e1 measurableSet_Ioc
  have i2 : IntegrableOn (fun σ => w.W σ * (P σ).g y) (Ioi kappa) :=
    IntegrableOn.congr_fun q2 e2 measurableSet_Ioi
  have i : IntegrableOn (fun σ => w.W σ * (P σ).g y) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi kappa_pos.le]; exact i1.union i2
  refine ⟨i, ?_⟩
  rw [split_int i, ← setIntegral_congr_fun measurableSet_Ioc e1,
    ← setIntegral_congr_fun measurableSet_Ioi e2, integral_add j1 q1, j2]
  unfold G Rg
  rw [split_int q]
  ring

omit F in
lemma dual_K {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    kappa / σ * x / Mt σ = x / Nt (kappa ^ 2 / σ) := by
  have hk := kappa_pos.ne'
  have h1 := Mt_pos hσ
  rw [Mt_dual hσ] at h1 ⊢
  have h2 : Nt (kappa ^ 2 / σ) ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  field_simp

lemma G_eq {y : ℝ} (hy : 0 < y) : IntegrableOn (fun σ => w.W σ * (P σ).g y) (Ioi 0) ∧
    w.G Q y = ∫ σ in Ioi 0, w.W σ * (P σ).g y := by
  have h1 : Tendsto (fun σ => kappa / σ * Real.exp (-(kappa ^ 2 / σ) * y) / Mt σ) (𝓝[>] 0)
      (𝓝 0) := by
    have h2 : Tendsto (fun t => Real.exp (-t * y) / Nt t) atTop (𝓝 (0 / 1)) := by
      refine Tendsto.div ?_ tendsto_Nt one_ne_zero
      refine Real.tendsto_exp_atBot.comp ?_
      have := tendsto_id.const_mul_atTop_of_neg (r := -y) (l := atTop) (f := fun t : ℝ => t)
        (by linarith)
      exact this.congr fun t => by ring
    rw [zero_div] at h2
    refine (h2.comp tendsto_dual).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (dual_K hσ _).symm
  obtain ⟨a, b⟩ := w.transform F hy.le h1
  exact ⟨a, by rw [b, mul_zero, zero_add]⟩

lemma G_zero : w.G Q 0 = w.W 0 := by
  have h1 : Tendsto (fun σ => kappa / σ * Real.exp (-(kappa ^ 2 / σ) * 0) / Mt σ) (𝓝[>] 0)
      (𝓝 1) := by
    have h2 : Tendsto (fun t => 1 / Nt t) atTop (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div tendsto_Nt one_ne_zero
    rw [div_one] at h2
    refine (h2.comp tendsto_dual).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [mul_zero, Real.exp_zero]
    exact (dual_K hσ _).symm
  obtain ⟨a, b⟩ := w.transform F le_rfl h1
  rw [b, mul_one]
  have e : EqOn (fun σ => w.W σ * (P σ).g 0) (fun _ => 0) (Ioi 0) := fun σ hσ => by
    dsimp only; rw [(F.pair σ hσ).g_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_zero, add_zero]

end mixture

end Weight

end LJ
