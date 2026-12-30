import LJLow.LowerQ
import LJLow.Upper

/-!
# The lower bound for the harmonic partition function

`quad_lower`: for `β = b ^ 60` large, the integral of `exp (-β q / 2)` over displacements of size
`b ^ (-23)`, `q` the quadratic form of the dynamical matrix of a finite set `S` of sites, is at least
`exp (-|S| (log β + ϑ + η) - C |∂S|)`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ

/-- Scaling of an integral. -/
lemma lint_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f) {r : ℝ}
    (hr : 0 < r) : ∫⁻ x, f (r • x) ∂μ = ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * ∫⁻ x, f x ∂μ := by
  have h1 := Measure.map_addHaar_smul μ hr.ne'
  have h2 : ∫⁻ x, f (r • x) ∂μ = ∫⁻ y, f y ∂(Measure.map (fun x => r • x) μ) :=
    (lintegral_map hf (measurable_const_smul r)).symm
  rw [h2, h1, lintegral_smul_measure, abs_of_pos (by positivity), smul_eq_mul]

lemma finrank_conf (κ : Type) [Fintype κ] : Module.finrank ℝ (κ → Plane) = 2 * Fintype.card κ := by
  rw [Module.finrank_pi_fintype]; simp [mul_comm]

/-- Displacements of size at most `r`. -/
def Dr (r : ℝ) : Set Plane := Metric.closedBall 0 r

lemma measurableSet_Dr (r : ℝ) : MeasurableSet (Dr r) := Metric.isClosed_closedBall.measurableSet

lemma mem_Dr {r : ℝ} {v : Plane} : v ∈ Dr r ↔ ‖v‖ ≤ r := mem_closedBall_zero_iff

lemma neg_Dr {r : ℝ} (v : Plane) (h : v ∈ Dr r) : -v ∈ Dr r := by rw [mem_Dr] at *; rwa [norm_neg]

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma co_smul (r : ℝ) (y : κ → Plane) (T : Matrix (κ × Fin 2) (κ × Fin 2) ℝ) :
    co (r • y) ⬝ᵥ T *ᵥ co (r • y) = r ^ 2 * (co y ⬝ᵥ T *ᵥ co y) := by
  have : co (r • y) = r • co y := by funext p; simp [co]
  rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

omit [DecidableEq κ] in
/-- Scaling of the integral. -/
lemma Iq_scale (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (z : κ → Site) {r R : ℝ} (hr : 0 < r) :
    Iq M (Dr (r * R)) ((r ^ 2)⁻¹) z = ENNReal.ofReal (r ^ (2 * Fintype.card κ)) * Iq M (Dr R) 1 z := by
  set f : (κ → Plane) → ℝ≥0∞ := {y : κ → Plane | ∀ i, y i ∈ Dr (r * R)}.indicator fun y =>
    ENNReal.ofReal (Real.exp (-((r ^ 2)⁻¹ / 2) * (co y ⬝ᵥ tmz M z *ᵥ co y))) with hf
  have hfm : Measurable f := (measurable_eq M _ z).indicator (measurableSet_pi (measurableSet_Dr _))
  have h1 := lint_smul (volume : Measure (κ → Plane)) hfm hr
  have h2 : ∀ y : κ → Plane, f (r • y) = {y : κ → Plane | ∀ i, y i ∈ Dr R}.indicator (fun y =>
      ENNReal.ofReal (Real.exp (-(1 / 2) * (co y ⬝ᵥ tmz M z *ᵥ co y)))) y := fun y => by
    have e1 : r • y ∈ {y : κ → Plane | ∀ i, y i ∈ Dr (r * R)} ↔ y ∈ {y : κ → Plane | ∀ i, y i ∈ Dr R} := by
      simp only [Set.mem_ofPred_eq, mem_Dr, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
      exact forall_congr' fun i => mul_le_mul_iff_right₀ hr
    by_cases h : y ∈ {y : κ → Plane | ∀ i, y i ∈ Dr R}
    · rw [hf, Set.indicator_of_mem (e1.mpr h), Set.indicator_of_mem h, co_smul]
      congr 2; field_simp
    · rw [hf, Set.indicator_of_notMem fun h' => h (e1.mp h'), Set.indicator_of_notMem h]
  simp_rw [h2] at h1
  rw [lintegral_indicator (measurableSet_pi (measurableSet_Dr _)), hf,
    lintegral_indicator (measurableSet_pi (measurableSet_Dr _)), finrank_conf] at h1
  unfold Iq
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

/-- The full Gaussian integral. -/
lemma Iq_univ {M : Site → Matrix (Fin 2) (Fin 2) ℝ} {z : κ → Site} (hP : (tmz M z).PosDef) :
    ∫⁻ y : κ → Plane, ENNReal.ofReal (Real.exp (-(1 / 2) * (co y ⬝ᵥ tmz M z *ᵥ co y))) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ (2 * Fintype.card κ) / Real.sqrt (tmz M z).det) := by
  have h1 := gauss_integral hP
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card κ) 2] at h1
  rw [← h1, ofReal_integral_eq_lintegral_ofReal (gauss_integrable hP) (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hc : Continuous fun x : κ × Fin 2 → ℝ => x ⬝ᵥ tmz M z *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  exact (co_mp (κ := κ)).lintegral_comp (f := fun x => ENNReal.ofReal (Real.exp (-(1 / 2) * (x ⬝ᵥ tmz M z *ᵥ x))))
    (Real.measurable_exp.comp (hc.measurable.const_mul _)).ennreal_ofReal

/-- Almost all of the Gaussian integral comes from a bounded set. -/
lemma Iq_large {M : Site → Matrix (Fin 2) (Fin 2) ℝ} {z : κ → Site} (hP : (tmz M z).PosDef) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ (2 * Fintype.card κ) / Real.sqrt (tmz M z).det)) :
    ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → c ≤ Iq M (Dr R) 1 z := by
  set g : (κ → Plane) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(1 / 2) * (co y ⬝ᵥ tmz M z *ᵥ co y))) with hg
  have hgm : Measurable g := measurable_eq M 1 z
  set A : ℕ → Set (κ → Plane) := fun N => {y | ∀ i, y i ∈ Dr (N : ℝ)} with hA
  have hAm : Monotone A := fun a b hab y hy i => by
    have h1 := hy i
    rw [mem_Dr] at h1 ⊢
    exact h1.trans (by exact_mod_cast hab)
  have hAu : ⋃ N, A N = univ := by
    refine eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, ‖y i‖)
    exact ⟨N, fun i => mem_Dr.mpr ((Finset.single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans hN)⟩
  have h1 : Tendsto (fun N => (volume.withDensity g) (A N)) atTop (𝓝 ((volume.withDensity g) (⋃ N, A N))) :=
    tendsto_measure_iUnion_atTop hAm
  rw [hAu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Iq_univ hP] at h1
  obtain ⟨N, hN⟩ := (h1.eventually (lt_mem_nhds hc)).exists
  refine ⟨N, fun R hR => hN.le.trans ?_⟩
  rw [withDensity_apply _ (measurableSet_pi (measurableSet_Dr _))]
  unfold Iq
  refine lintegral_mono_set fun y hy i => ?_
  have h1 := hy i
  rw [mem_Dr] at h1 ⊢
  exact h1.trans hR

end

/-- The kernel at zero displacement bounds the integral of a single site. -/
lemma Iq_single (M : Site → Matrix (Fin 2) (Fin 2) ℝ) : ∃ C : ℝ, ∀ (v : Site) (r R : ℝ), 0 < r → 1 ≤ R →
    ENNReal.ofReal (r ^ 2 * Real.exp (-C)) ≤ IqA M (Dr (r * R)) ((r ^ 2)⁻¹) {v} := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i j, |M 0 i j| ≤ B :=
    ⟨∑ i, ∑ j, |M 0 i j|, fun i j => (Finset.single_le_sum (f := fun j => |M 0 i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M 0 i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩
  refine ⟨2 * B, fun v r R hr hR => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hc : Fintype.card ↥({v} : Finset Site) = 1 := by simp
  unfold IqA
  rw [Iq_scale M _ hr, hc, mul_one, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right ?_ _
  -- a square of volume one
  have h1 : ∀ y ∈ {y : ↥({v} : Finset Site) → Plane | ∀ i, y i ∈ Sq (WithLp.toLp 2 fun _ => -(1 / 2 : ℝ)) 1},
      ENNReal.ofReal (Real.exp (-(2 * B))) ≤
        ENNReal.ofReal (Real.exp (-(1 / 2) * (co y ⬝ᵥ tmz M Subtype.val *ᵥ co y))) := fun y hy => by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have e1 : co y ⬝ᵥ tmz M Subtype.val *ᵥ co y =
        bf (M 0) (y ⟨v, Finset.mem_singleton_self v⟩) (y ⟨v, Finset.mem_singleton_self v⟩) := by
      rw [tmz_sum, Fintype.sum_eq_single ⟨v, Finset.mem_singleton_self v⟩ fun w hw =>
        absurd (Subtype.ext (Finset.mem_singleton.mp w.2)) hw,
        Fintype.sum_eq_single ⟨v, Finset.mem_singleton_self v⟩ fun w hw =>
        absurd (Subtype.ext (Finset.mem_singleton.mp w.2)) hw, sub_self]
    have h2 := bf_le hB (y ⟨v, Finset.mem_singleton_self v⟩)
    have h3 := hy ⟨v, Finset.mem_singleton_self v⟩
    set w := y ⟨v, Finset.mem_singleton_self v⟩
    have h4 : ‖w‖ ^ 2 ≤ 1 := by
      have a0 := h3 0
      have a1 := h3 1
      simp only at a0 a1
      rw [norm_two]; nlinarith [a0.1, a0.2, a1.1, a1.2]
    rw [e1]
    have h5 := (abs_le.mp h2).2
    have h6 : 4 * B * ‖w‖ ^ 2 ≤ 4 * B * 1 := by gcongr
    linarith
  have hsub : {y : ↥({v} : Finset Site) → Plane | ∀ i, y i ∈ Sq (WithLp.toLp 2 fun _ => -(1 / 2 : ℝ)) 1} ⊆
      {y | ∀ i, y i ∈ Dr R} := fun y hy i => by
    have a0 := hy i 0
    have a1 := hy i 1
    simp only at a0 a1
    rw [mem_Dr]
    refine le_trans ?_ hR
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [norm_two]; nlinarith [a0.1, a0.2, a1.1, a1.2]
  unfold Iq
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine le_trans ?_ (setLIntegral_mono' (measurableSet_pi (measurableSet_Sq _ _)) h1)
  rw [setLIntegral_const, volume_pi_const, volume_Sq _ zero_le_one, hc]
  simp

open Classical in
/-- Sites of `S` at distance at most `r` from the other sites. -/
noncomputable def bdr (ℓ r : ℝ) (S : Finset Site) : Finset Site :=
  S.filter fun s => ∃ p : Site, p ∉ S ∧ ‖triPoint ℓ s - triPoint ℓ p‖ ≤ r

/-- A translate of the box. -/
def tile (N : ℕ) (τ : Site) : Finset Site := (box0 N).image (· + (N * τ.1, N * τ.2))

lemma mem_tile {N : ℕ} (hN : 0 < N) {τ v : Site} : v ∈ tile N τ ↔ (v.1 / N, v.2 / N) = τ := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  unfold tile box0
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hw
    ext
    · simp only [Prod.fst_add]
      rw [Int.add_mul_ediv_left _ _ hN'.ne', Int.ediv_eq_zero_of_lt hw.1.1 hw.1.2, zero_add]
    · simp only [Prod.snd_add]
      rw [Int.add_mul_ediv_left _ _ hN'.ne', Int.ediv_eq_zero_of_lt hw.2.1 hw.2.2, zero_add]
  · rintro rfl
    refine ⟨(v.1 % N, v.2 % N), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩, Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩
    · ext
      · exact Int.emod_add_mul_ediv _ _
      · exact Int.emod_add_mul_ediv _ _

lemma tile_dist {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ} (hN : 0 < N) {τ v p : Site} (hv : v ∈ tile N τ) (hp : p ∈ tile N τ) :
    ‖triPoint ℓ v - triPoint ℓ p‖ ≤ 2 * N * ℓ := by
  unfold tile box0 at hv hp
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at ha hc
  rw [← triPoint_sub', add_sub_add_right_eq_sub]
  have h1 : |((a - c).1 : ℝ)| ≤ N := by
    have : |(a - c).1| ≤ N := by rw [Prod.fst_sub, abs_le]; omega
    exact_mod_cast this
  have h2 : |((a - c).2 : ℝ)| ≤ N := by
    have : |(a - c).2| ≤ N := by rw [Prod.snd_sub, abs_le]; omega
    exact_mod_cast this
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_triPoint_sq, hexNat_cast]
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  set x := ((a - c).1 : ℝ)
  set y := ((a - c).2 : ℝ)
  have h5 : x ^ 2 + x * y + y ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_le_sq' h3.1 h3.2, sq_le_sq' h4.1 h4.2]
  nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg ℓ)]

/-- The decomposition of a finite set of sites into tiles and single sites. -/
lemma IqA_tiles (M : Site → Matrix (Fin 2) (Fin 2) ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {r t : ℝ} {N : ℕ} (hN : 0 < N) {a b : ℝ≥0∞}
    (ha : a ^ N ^ 2 ≤ IqA M (Dr r) t (box0 N)) (hb : ∀ v, b ≤ IqA M (Dr r) t {v}) (hb1 : b ≤ a) (S : Finset Site) :
    ∃ k : ℕ, k ≤ (bdr ℓ (2 * N * ℓ) S).card ∧ k ≤ S.card ∧ a ^ (S.card - k) * b ^ k ≤ IqA M (Dr r) t S := by
  classical
  have hD := measurableSet_Dr r
  have hs : ∀ v ∈ Dr r, -v ∈ Dr r := fun v hv => neg_Dr v hv
  set T : Finset Site := (S.image fun v => ((v.1 / N, v.2 / N) : Site)).filter fun τ => tile N τ ⊆ S with hT
  set U := T.biUnion (tile N) with hU
  have hUS : U ⊆ S := Finset.biUnion_subset.mpr fun τ hτ => (Finset.mem_filter.mp hτ).2
  set R := S \ U with hR
  have hdis : (T : Set Site).PairwiseDisjoint (tile N) := fun τ _ σ _ hne => by
    refine Finset.disjoint_left.mpr fun v h1 h2 => hne ?_
    rw [← (mem_tile hN).mp h1, ← (mem_tile hN).mp h2]
  have hcard : ∀ τ, (tile N τ).card = N ^ 2 := fun τ => by
    unfold tile; rw [Finset.card_image_of_injective _ (add_left_injective _), card_box0]
  have hUc : U.card = T.card * N ^ 2 := by
    rw [hU, Finset.card_biUnion hdis]; simp [hcard]
  have hRc : R.card = S.card - U.card := Finset.card_sdiff_of_subset hUS
  have hUS' := Finset.card_le_card hUS
  refine ⟨R.card, ?_, Finset.card_le_card Finset.sdiff_subset, ?_⟩
  · refine Finset.card_le_card fun v hv => ?_
    obtain ⟨hvS, hvU⟩ := Finset.mem_sdiff.mp hv
    set τ : Site := (v.1 / N, v.2 / N) with hτ
    have hvτ : v ∈ tile N τ := (mem_tile hN).mpr rfl
    have h1 : ¬ tile N τ ⊆ S := fun h => hvU (Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨v, hvS, rfl⟩, h⟩, hvτ⟩)
    obtain ⟨p, hp, hpS⟩ := Finset.not_subset.mp h1
    exact Finset.mem_filter.mpr ⟨hvS, p, hpS, tile_dist hℓ hN hvτ hp⟩
  · have h1 : a ^ U.card ≤ IqA M (Dr r) t U := by
      refine le_trans ?_ (IqA_biUnion M hD hs t T (tile N) hdis)
      rw [hUc, mul_comm, pow_mul]
      refine le_trans (le_of_eq (Finset.prod_const _).symm) (Finset.prod_le_prod fun τ _ => ?_)
      unfold tile; rw [IqA_image]; exact ha
    have h2 : b ^ R.card ≤ IqA M (Dr r) t R := by
      have h3 := IqA_biUnion M hD hs t R (fun v => {v}) fun v _ w _ hne => Finset.disjoint_singleton.mpr hne
      rw [Finset.biUnion_singleton_eq_self] at h3
      refine le_trans ?_ h3
      exact le_trans (le_of_eq (Finset.prod_const _).symm) (Finset.prod_le_prod fun v _ => hb v)
    have h3 : S.card - R.card = U.card := by omega
    rw [h3]
    have h4 := IqA_union M hD hs t (Finset.disjoint_sdiff (s := U) (t := S))
    rw [Finset.union_sdiff_of_subset hUS] at h4
    exact (mul_le_mul' h1 h2).trans h4

/-- The Gaussian integral of a box. -/
lemma box_gauss {M : Site → Matrix (Fin 2) (Fin 2) ℝ} {N : ℕ} (hN : 0 < N) (hP : (tm M (box0 N)).PosDef) {g η : ℝ}
    (hη : 0 < η) (h : Real.log (tm M (box0 N)).det ≤ (N : ℝ) ^ 2 * (2 * (g + Real.log (2 * Real.pi)) - η)) :
    ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ENNReal.ofReal (Real.exp (-g) ^ N ^ 2) ≤ IqA M (Dr R) 1 (box0 N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine Iq_large (z := (Subtype.val : ↥(box0 N) → Site)) hP ?_
  change _ < ENNReal.ofReal (_ / Real.sqrt (tm M (box0 N)).det)
  have hd0 := hP.det_pos
  generalize (tm M (box0 N)).det = d at *
  rw [Fintype.card_coe, card_box0]
  have h2π : 0 < 2 * Real.pi := by positivity
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  rw [pow_mul, Real.sq_sqrt h2π.le, ← Real.exp_nat_mul]
  have h3 : (2 * Real.pi) ^ N ^ 2 / Real.sqrt d =
      Real.exp ((N ^ 2 : ℕ) * Real.log (2 * Real.pi) - Real.log d / 2) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log h2π, ← Real.log_sqrt hd0.le, Real.exp_log (Real.sqrt_pos.mpr hd0)]
  rw [h3]
  refine Real.exp_lt_exp.mpr ?_
  push_cast
  have h5 : 0 < (N : ℝ) ^ 2 * η := by positivity
  nlinarith

/-- The assembly for given bounds of the box and the single sites. -/
lemma quad_lower_aux (M : Site → Matrix (Fin 2) (Fin 2) ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ} (hN : 0 < N) {g C₁ R₀ : ℝ}
    (h1 : ∀ (v : Site) (r R : ℝ), 0 < r → 1 ≤ R →
      ENNReal.ofReal (r ^ 2 * Real.exp (-C₁)) ≤ IqA M (Dr (r * R)) ((r ^ 2)⁻¹) {v})
    (h2 : ∀ R, R₀ ≤ R → ENNReal.ofReal (Real.exp (-g) ^ N ^ 2) ≤ IqA M (Dr R) 1 (box0 N)) {b : ℝ} (hb1 : 1 ≤ b)
    (hbR : R₀ ≤ b) (A : Finset Site) :
    ENNReal.ofReal (Real.exp (-(A.card * (60 * Real.log b + g)) - max 0 (C₁ - g) * (bdr ℓ (2 * N * ℓ) A).card)) ≤
        IqA M (Dr ((b ^ 23)⁻¹)) (b ^ 60) A := by
  have hb0 : 0 < b := by linarith
  have hbR' : R₀ ≤ b ^ 7 := hbR.trans (le_self_pow₀ hb1 (by norm_num))
  have e1 : (b ^ 23)⁻¹ = (b ^ 30)⁻¹ * b ^ 7 := by field_simp
  have e2 : b ^ 60 = (((b ^ 30)⁻¹) ^ 2)⁻¹ := by rw [inv_pow, inv_inv]; ring
  have hr0 : 0 < (b ^ 30)⁻¹ := by positivity
  have hlogb : Real.exp (-(60 * Real.log b)) = ((b ^ 30)⁻¹) ^ 2 := by
    rw [Real.exp_neg, show 60 * Real.log b = ((60 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_nat_mul,
      Real.exp_log hb0, inv_pow]; congr 1; ring
  set C := max 0 (C₁ - g) with hC
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC1 : C₁ - g ≤ C := le_max_right _ _
  have ha : ENNReal.ofReal (Real.exp (-(60 * Real.log b + g))) ^ N ^ 2 ≤ IqA M (Dr ((b ^ 23)⁻¹)) (b ^ 60) (box0 N) := by
    rw [e1, e2]
    unfold IqA
    rw [Iq_scale M _ hr0, Fintype.card_coe, card_box0, ← ENNReal.ofReal_pow (Real.exp_pos _).le, neg_add, Real.exp_add,
      mul_pow, ENNReal.ofReal_mul (by positivity), hlogb, ← pow_mul]
    exact mul_le_mul_right (h2 _ hbR') _
  have hb : ∀ v, ENNReal.ofReal (Real.exp (-(60 * Real.log b + g + C))) ≤ IqA M (Dr ((b ^ 23)⁻¹)) (b ^ 60) {v} :=
    fun v => by
      rw [e1, e2]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h1 v _ _ hr0 (one_le_pow₀ hb1))
      rw [← hlogb, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨k, hk1, hk2, hk⟩ := IqA_tiles M hℓ hN ha hb
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) A
  refine le_trans ?_ hk
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [Nat.cast_sub hk2]
  have h6 : (k : ℝ) ≤ (bdr ℓ (2 * N * ℓ) A).card := by exact_mod_cast hk1
  have h7 := mul_le_mul_of_nonneg_left h6 hC0
  linarith

/-- **The lower bound for the harmonic partition function.** -/
theorem quad_lower {m n ℓ : ℝ} (S : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) :
    ∃ (C r b₁ : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ A : Finset Site,
      ENNReal.ofReal (Real.exp (-(A.card * (60 * Real.log b + (thL m n ℓ + η))) - C * (bdr ℓ r A).card)) ≤
        IqA (dynK m n ℓ) (Dr ((b ^ 23)⁻¹)) (b ^ 60) A := by
  obtain ⟨c, hc, hlow⟩ := S.dynK_lower hn hm hℓ
  have hM := SPair.summable_dynK hn hm hℓ
  have hs := SPair.dynK_symm m n ℓ
  have he := SPair.dynK_even m n ℓ
  have hpd := tm_posDef hM hs he hc hlow
  have h1 := tm_log_det_le hM hs he hc hlow hη
  obtain ⟨N, hN1, hN⟩ := (h1.and (eventually_ge_atTop 1)).exists
  have hN0 : 0 < N := hN
  obtain ⟨C₁, hC₁⟩ := Iq_single (dynK m n ℓ)
  obtain ⟨R₀, hR₀⟩ := box_gauss (g := thL m n ℓ + η) hN0 (hpd (box0 N)) hη (hN1.trans (by
    have e : 2 * (thL m n ℓ + η + Real.log (2 * Real.pi)) - η = ldD m n ℓ + η := by unfold thL; ring
    rw [e]; rfl))
  exact ⟨max 0 (C₁ - (thL m n ℓ + η)), 2 * N * ℓ, max 1 R₀, le_max_left _ _, by positivity, le_max_left _ _,
    fun b hb A => quad_lower_aux (dynK m n ℓ) hℓ hN0 hC₁ hR₀ ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb) A⟩

end LJ.Low