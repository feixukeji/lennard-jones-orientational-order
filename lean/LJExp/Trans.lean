import LJExp.Variation

/-!
# Every Gibbs state is translation invariant

For bounded local `F ≥ 0` and every vector `v`, `2 E F(X) ≤ E F(X + v) + E F(X - v)`.  Hence
`z ↦ E F(X + z)` is midpoint convex and bounded, so it is constant.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ} {P : Measure Config}

/-- `F` depends only on the configuration in the disc of radius `M`. -/
def Loc (M : ℝ) (F : Config → ℝ≥0∞) : Prop :=
  ∀ S T : Config, S.1 ∩ Metric.closedBall 0 M = T.1 ∩ Metric.closedBall 0 M → F S = F T

lemma loc_deform {M R : ℝ} (hR : 0 < R) {w : Plane}
    (hRM : Real.log (1 + (M + 2 * ‖w‖) ^ 2) ≤ R) {F : Config → ℝ≥0∞} (hF : Loc M F) {ξ : Config}
    (hξ : ∀ y ∈ ξ.1, M + 2 * ‖w‖ < ‖y‖) {N : ℕ} (x : Fin N → Plane) :
    F ((ξ.add fun i => df R w (x i)).shift (-w)) = F (ξ.add x) := by
  have hw := norm_nonneg w
  have hone : ∀ a, ‖a‖ ≤ M + 2 * ‖w‖ → df R w a + -w = a := by
    intro a ha
    have h1 : lg a ≤ R := by
      refine le_trans ?_ hRM
      unfold lg
      exact Real.log_le_log (by positivity)
        (by linarith [pow_le_pow_left₀ (norm_nonneg a) ha 2])
    unfold df
    rw [lam_eq_one hR h1, one_smul, add_neg_cancel_right]
  have hfar : ∀ a, M + 2 * ‖w‖ < ‖a‖ → M < ‖df R w a + -w‖ := by
    intro a ha
    have e : df R w a + -w = a - (1 - lam R a) • w := by
      unfold df; rw [sub_smul, one_smul]; abel
    have h1 : ‖(1 - lam R a) • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [lam_le_one R a])]
      exact mul_le_of_le_one_left hw (by linarith [lam_nonneg R a])
    have h2 := norm_sub_norm_le a ((1 - lam R a) • w)
    rw [e]; linarith
  refine hF _ _ ?_
  change ((fun y => y + -w) '' (range (fun i => df R w (x i)) ∪ ξ.1)) ∩ Metric.closedBall 0 M =
    (range x ∪ ξ.1) ∩ Metric.closedBall 0 M
  ext z
  constructor
  · rintro ⟨⟨y, hy | hy, rfl⟩, hz⟩
    · obtain ⟨i, rfl⟩ := hy
      dsimp only at hz ⊢
      by_cases h : ‖x i‖ ≤ M + 2 * ‖w‖
      · rw [hone _ h] at hz ⊢
        exact ⟨Or.inl ⟨i, rfl⟩, hz⟩
      · rw [mem_closedBall_zero_iff] at hz
        exact absurd hz (not_le.mpr (hfar _ (not_le.mp h)))
    · dsimp only at hz
      rw [mem_closedBall_zero_iff, ← sub_eq_add_neg] at hz
      have h1 := norm_sub_norm_le y w
      linarith [hξ y hy]
  · rintro ⟨hz | hz, hb⟩
    · obtain ⟨i, rfl⟩ := hz
      have h := mem_closedBall_zero_iff.mp hb
      exact ⟨⟨df R w (x i), Or.inl ⟨i, rfl⟩, hone _ (by linarith)⟩, hb⟩
    · have h := mem_closedBall_zero_iff.mp hb
      linarith [hξ z hz]

lemma norm_gt_of_not_mem_box {L : ℕ} {y : Plane} (h : y ∉ box L) : (L : ℝ) < ‖y‖ := by
  by_contra hle
  rw [not_lt] at hle
  refine h (mem_box'.mpr fun i => ?_)
  have := abs_le.mp ((abs_coord_le y i).trans hle)
  exact ⟨this.1, by linarith [this.2]⟩

lemma mem_box_of_norm {L : ℕ} {y : Plane} (h : ‖y‖ ≤ L) : y ∈ box L := by
  by_contra hc
  exact absurd h (not_le.mpr (norm_gt_of_not_mem_box hc))

lemma measurable_gWeight_df (hn : 2 < n) (hm : n < m) {ξ : Config} (hξ : ∀ a, nb n ξ a ≠ ⊤) (R : ℝ)
    (w : Plane) (N : ℕ) :
    Measurable fun x : Fin N → Plane => gWeight m n β μ ξ (fun i => df R w (x i)) := by
  simp only [gWeight_eq hn hm hξ]
  have h1 : Measurable fun x : Fin N → Plane => fun i => df R w (x i) :=
    measurable_pi_iff.mpr fun i => (continuous_df R w).measurable.comp (measurable_pi_apply i)
  exact (((measurable_ham hn hm ξ N).comp h1).const_mul (-β)).exp.ennreal_ofReal

/-- The midpoint inequality. -/
theorem midpoint (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (hP : IsGibbs m n β μ P)
    {F : Config → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ S, F S ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hloc : Loc M F) (v : Plane) :
    2 * ∫⁻ S, F S ∂P ≤ ∫⁻ S, F (S.shift v) ∂P + ∫⁻ S, F (S.shift (-v)) ∂P := by
  classical
  obtain ⟨K, hK, hlip⟩ := exists_lip
  obtain ⟨CV, hCV, hsec⟩ := second_V hn hm
  obtain ⟨C₀, hC₀, hD⟩ := Dd_mean hn hm hβ μ
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη' : (0 : ℝ) < η := hη
  have hvn := norm_nonneg v
  -- the radius
  set A : ℝ := β * (CV * (8 * K ^ 2 * ‖v‖ ^ 2)) + 48 * K ^ 2 * ‖v‖ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set l : ℝ := Real.log (1 + (M + 2 * ‖v‖) ^ 2) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by nlinarith [sq_nonneg (M + 2 * ‖v‖)])
  set R : ℝ := 1 + 10 * K * ‖v‖ + l + 2 * C₀ * A / η with hR
  have q1 : 0 ≤ 10 * K * ‖v‖ := by positivity
  have q2 : 0 ≤ 2 * C₀ * A / η := by positivity
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hR0 : 0 < R := by linarith
  have hRv : 10 * K * ‖v‖ ≤ R := by rw [hR]; linarith
  have hRl : l ≤ R := by rw [hR]; linarith
  have hRη : 2 * C₀ * A / η ≤ R := by rw [hR]; linarith
  have hv' : ‖-v‖ = ‖v‖ := norm_neg v
  set c := c2 β CV K R v with hc
  have hcA : c = A / R ^ 2 := by
    rw [hc, hA]; unfold c2 c1; field_simp
  have hc0 : 0 ≤ c := by rw [hcA]; positivity
  have hcη : C₀ * c * (1 + R) ≤ η := by
    rw [div_le_iff₀ hη'] at hRη
    have e : C₀ * c * (1 + R) = C₀ * A * (1 + R) / R ^ 2 := by rw [hcA]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : C₀ * A * (1 + R) ≤ C₀ * A * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hRη hR0.le
    nlinarith
  -- the square
  have heR := Real.exp_pos R
  set L : ℕ := ⌈Real.exp R + ‖v‖ + M + 2 * ‖v‖⌉₊ with hLdef
  have hLge : Real.exp R + ‖v‖ + M + 2 * ‖v‖ ≤ L := Nat.le_ceil _
  have hLsupp : ∀ y ∉ box L, 2 * R < lg y := by
    intro y hy
    by_contra h
    have := norm_le_of_lg (not_lt.mp h)
    linarith [norm_gt_of_not_mem_box hy]
  have hT : ∀ w : Plane, ‖w‖ = ‖v‖ → ∀ x ∈ box L, df R w x ∈ box L := by
    intro w hw x hx
    by_cases h : lg x < 2 * R
    · refine mem_box_of_norm ?_
      have h1 := norm_le_of_lg h.le
      have h2 : ‖lam R x • w‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (lam_nonneg R x), hw]
        exact mul_le_of_le_one_left hvn (lam_le_one R x)
      have h3 := norm_add_le x (lam R x • w)
      unfold df; linarith
    · unfold df
      rwa [lam_eq_zero hR0 (not_lt.mp h), zero_smul, add_zero]
  -- the comparison
  set G : Config → ℝ≥0∞ := fun S => F (S.shift (-v)) + F (S.shift v) + Dd m n R c S with hG
  have hGm : Measurable G := ((hF.comp (Config.measurable_shift' (-v))).add
    (hF.comp (Config.measurable_shift' v))).add (measurable_Dd m n R c)
  have key : ∫⁻ S, 2 * F S ∂P ≤ ∫⁻ S, G S ∂P := by
    rw [hP.dlr (intPt (-(L : ℤ), -(L : ℤ))) (2 * L + 1) (by positivity) (fun S => 2 * F S)
        (hF.const_mul 2),
      hP.dlr (intPt (-(L : ℤ), -(L : ℤ))) (2 * L + 1) (by positivity) G hGm]
    refine lintegral_mono_ae ?_
    filter_upwards [Tf_ne_top hn hm hP 0] with S hS
    refine mul_le_mul_right ?_ _
    change poissonInt (box L) (fun _ x => gWeight m n β μ (S.out (box L)) x *
      (2 * F ((S.out (box L)).add x))) ≤ poissonInt (box L) (fun _ x =>
        gWeight m n β μ (S.out (box L)) x * G ((S.out (box L)).add x))
    set ξ := S.out (box L) with hξ
    have hTle : Tf n ξ 0 ≤ Tf n S 0 := by
      refine ENNReal.tsum_le_tsum fun j => mul_le_mul_right ?_ _
      unfold cnt
      rw [hξ, S.meas_out (measurableSet_box L)]
      exact Measure.restrict_apply_le _ _
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have hnb : ∀ a, nb n ξ a ≠ ⊤ := fun a =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hS hTle)))
        ((nb_le_Tf hn0 ξ (mem_cell_idx a)).trans (mul_le_mul_right (Tf_le_Tf_zero hn0 ξ _) _))
    have hξfar : ∀ y ∈ ξ.1, M + 2 * ‖v‖ < ‖y‖ := fun y hy => by
      linarith [norm_gt_of_not_mem_box hy.2]
    unfold poissonInt
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun N => mul_le_mul_right ?_ _) _
    set ν := (volume : Measure (Fin N → Plane)).restrict (univ.pi fun _ => box L) with hν
    have hms : MeasurableSet (univ.pi fun _ : Fin N => box L) :=
      MeasurableSet.univ_pi fun _ => measurableSet_box L
    set f : Plane → (Fin N → Plane) → ℝ≥0∞ := fun w x =>
      ENNReal.ofReal (∏ i, jac R w (x i)) * gWeight m n β μ ξ (fun i => df R w (x i)) *
        F (ξ.add x) with hf
    have hfm : ∀ w, AEMeasurable (f w) ν := by
      intro w
      refine AEMeasurable.mul (Measurable.aemeasurable ?_) ?_
      · refine Measurable.mul ?_ (measurable_gWeight_df hn hm hnb R w N)
        exact (Finset.measurable_prod _ fun i _ =>
          (continuous_jac R w).measurable.comp (measurable_pi_apply i)).ennreal_ofReal
      · exact (hF.comp_aemeasurable (aemeasurable_add ξ N)).restrict
    have hstep : ∀ w : Plane, ‖w‖ = ‖v‖ → ∫⁻ x, f w x ∂ν ≤
        ∫⁻ x, gWeight m n β μ ξ x * F ((ξ.add x).shift (-w)) ∂ν := by
      intro w hw
      have h1 := lintegral_df hK hlip hR0 (w := w) (by rw [hw]; exact hRv) (measurableSet_box L)
        (hT w hw) N (fun y => gWeight m n β μ ξ y * F ((ξ.add y).shift (-w)))
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h1
      simp only [hf]
      rw [loc_deform hR0 (by rw [hw]; exact hRl) hloc (by rw [hw]; exact hξfar) x, mul_assoc]
    calc ∫⁻ x, gWeight m n β μ ξ x * (2 * F (ξ.add x)) ∂ν
        ≤ ∫⁻ x, (f v x + f (-v) x + gWeight m n β μ ξ x * Dd m n R c (ξ.add x)) ∂ν := by
          refine lintegral_mono_ae ?_
          rw [hν, ae_restrict_iff' hms]
          filter_upwards [ae_injective N] with x hxi hx
          have h1 := variation (β := β) (μ := μ) hK hlip hR0 hRv hCV hsec hn hm hβ hLsupp hnb hxi
            fun i => hx i (mem_univ i)
          have h2 := mul_le_mul_left h1 (F (ξ.add x))
          rw [add_mul, add_mul] at h2
          have e : gWeight m n β μ ξ x * (2 * F (ξ.add x)) =
              2 * gWeight m n β μ ξ x * F (ξ.add x) := by ring
          rw [e]
          refine h2.trans (add_le_add_right ?_ _)
          exact mul_le_of_le_one_right zero_le (hF1 _)
      _ = ∫⁻ x, f v x ∂ν + ∫⁻ x, f (-v) x ∂ν +
            ∫⁻ x, gWeight m n β μ ξ x * Dd m n R c (ξ.add x) ∂ν := by
          have hsum : AEMeasurable (fun x => f v x + f (-v) x) ν := (hfm v).add (hfm (-v))
          rw [lintegral_add_left' hsum, lintegral_add_left' (hfm v)]
      _ ≤ ∫⁻ x, gWeight m n β μ ξ x * F ((ξ.add x).shift (-v)) ∂ν +
            ∫⁻ x, gWeight m n β μ ξ x * F ((ξ.add x).shift v) ∂ν +
            ∫⁻ x, gWeight m n β μ ξ x * Dd m n R c (ξ.add x) ∂ν := by
          refine add_le_add_left (add_le_add (hstep v rfl) ?_) _
          have := hstep (-v) hv'
          rwa [neg_neg] at this
      _ ≤ ∫⁻ x, (gWeight m n β μ ξ x * F ((ξ.add x).shift (-v)) +
            gWeight m n β μ ξ x * F ((ξ.add x).shift v) +
            gWeight m n β μ ξ x * Dd m n R c (ξ.add x)) ∂ν :=
          (add_le_add_left (le_lintegral_add _ _) _).trans (le_lintegral_add _ _)
      _ = _ := lintegral_congr fun x => by simp only [hG]; ring
  rw [lintegral_const_mul _ hF] at key
  refine key.trans ?_
  have hm1 : Measurable fun S : Config => F (S.shift (-v)) := hF.comp (Config.measurable_shift' (-v))
  have hm2 : Measurable fun S : Config => F (S.shift v) := hF.comp (Config.measurable_shift' v)
  have hm12 : Measurable fun S : Config => F (S.shift (-v)) + F (S.shift v) := hm1.add hm2
  simp only [hG]
  rw [lintegral_add_left hm12, lintegral_add_left hm1, add_comm (∫⁻ S, F (S.shift (-v)) ∂P)]
  refine add_le_add_right ((hD P hP R c hR0.le hc0).trans ?_) _
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hcη

/-- Bounded midpoint convex functions are constant. -/
lemma const_of_midpoint {a : Plane → ℝ} (h1 : ∀ z, a z ≤ 1)
    (h : ∀ z v, 2 * a z ≤ a (z + v) + a (z - v)) (v : Plane) : a v = a 0 := by
  have key : ∀ z w, a (z + w) ≤ a z := by
    intro z w
    by_contra hlt
    rw [not_le] at hlt
    set d := a (z + w) - a z with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    have hstep : ∀ j : ℕ, d ≤ a (z + ((j : ℝ) + 1) • w) - a (z + (j : ℝ) • w) := by
      intro j
      induction j with
      | zero => simp [hd]
      | succ j ih =>
        have h2 := h (z + ((j : ℝ) + 1) • w) w
        have e1 : z + ((j : ℝ) + 1) • w + w = z + ((j : ℝ) + 1 + 1) • w := by module
        have e2 : z + ((j : ℝ) + 1) • w - w = z + (j : ℝ) • w := by module
        rw [e1, e2] at h2
        push_cast
        linarith
    have hj : ∀ j : ℕ, a z + j * d ≤ a (z + (j : ℝ) • w) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hstep j
        push_cast
        linarith
    obtain ⟨j, hj1⟩ := exists_nat_gt ((1 - a z) / d)
    rw [div_lt_iff₀ hd0] at hj1
    linarith [hj j, h1 (z + (j : ℝ) • w)]
  refine le_antisymm (by simpa using key 0 v) ?_
  simpa using key v (-v)

/-! ### Local events generate -/

/-- Events which depend on the configuration in a disc. -/
def locEvents : Set (Set Config) :=
  {A | ∃ M : ℕ, ∃ B : Set Config, MeasurableSet B ∧
    A = (fun S : Config => S.inn (Metric.closedBall 0 (M : ℝ))) ⁻¹' B}

lemma inn_inn {S : Config} {A B : Set Plane} (h : A ⊆ B) : (S.inn B).inn A = S.inn A := by
  apply Config.ext'
  rw [Config.inn_carrier, Config.inn_carrier, Config.inn_carrier, inter_assoc,
    inter_eq_right.mpr h]

lemma isPiSystem_locEvents : IsPiSystem locEvents := by
  rintro _ ⟨M₁, B₁, hB₁, rfl⟩ _ ⟨M₂, B₂, hB₂, rfl⟩ -
  have hs : ∀ M : ℕ, M ≤ max M₁ M₂ → Metric.closedBall (0 : Plane) (M : ℝ) ⊆
      Metric.closedBall 0 ((max M₁ M₂ : ℕ) : ℝ) := fun M h =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  refine ⟨max M₁ M₂, (fun S : Config => S.inn (Metric.closedBall 0 (M₁ : ℝ))) ⁻¹' B₁ ∩
    (fun S : Config => S.inn (Metric.closedBall 0 (M₂ : ℝ))) ⁻¹' B₂,
    (Config.measurable_inn measurableSet_closedBall hB₁).inter
      (Config.measurable_inn measurableSet_closedBall hB₂), ?_⟩
  ext S
  simp only [mem_inter_iff, mem_preimage, inn_inn (hs M₁ (le_max_left _ _)),
    inn_inn (hs M₂ (le_max_right _ _))]

lemma generateFrom_locEvents : (inferInstance : MeasurableSpace Config) =
    MeasurableSpace.generateFrom locEvents := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · change MeasurableSpace.comap Config.meas inferInstance ≤ _
    rw [← measurable_iff_comap_le]
    refine @Measure.measurable_of_measurable_coe _ _ _ (MeasurableSpace.generateFrom locEvents) _
      fun B hB => ?_
    have e : (fun S : Config => S.meas B) = fun S => ⨆ M : ℕ,
        (S.inn (Metric.closedBall 0 (M : ℝ))).meas B := by
      funext S
      have h1 : B = ⋃ M : ℕ, B ∩ Metric.closedBall 0 (M : ℝ) := by
        rw [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
      have hmono : Monotone fun M : ℕ => B ∩ Metric.closedBall (0 : Plane) (M : ℝ) := fun M M' h =>
        inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by exact_mod_cast h))
      conv_lhs => rw [h1]
      rw [hmono.measure_iUnion]
      refine iSup_congr fun M => ?_
      rw [S.meas_inn measurableSet_closedBall, Measure.restrict_apply hB]
    rw [e]
    letI : MeasurableSpace Config := MeasurableSpace.generateFrom locEvents
    refine Measurable.iSup fun M U hU => ?_
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨M, (fun T : Config => T.meas B) ⁻¹' U,
        (Measure.measurable_coe hB).comp Config.measurable_meas hU, rfl⟩
  · rintro _ ⟨M, B, hB, rfl⟩
    exact Config.measurable_inn measurableSet_closedBall hB

/-- Section 11.5: every Gibbs state is translation invariant. -/
theorem gibbsStationary : GibbsStationary := by
  intro m n β μ hn hm hβ P hP
  have := hP.prob
  refine ⟨hP.prob, fun z => ?_⟩
  have := (hP.shift z).prob
  refine ext_of_generate_finite locEvents generateFrom_locEvents isPiSystem_locEvents ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨M, B, hB, rfl⟩
  set A := (fun S : Config => S.inn (Metric.closedBall 0 (M : ℝ))) ⁻¹' B with hA
  have hAm : MeasurableSet A := Config.measurable_inn measurableSet_closedBall hB
  set F : Config → ℝ≥0∞ := A.indicator 1 with hF
  have hFm : Measurable F := measurable_one.indicator hAm
  have hF1 : ∀ S, F S ≤ 1 := fun S => indicator_le_self' (fun _ _ => zero_le) S
  have hloc : Loc M F := by
    intro S T h
    have e : S.inn (Metric.closedBall 0 (M : ℝ)) = T.inn (Metric.closedBall 0 (M : ℝ)) := by
      apply Config.ext'
      rw [Config.inn_carrier, Config.inn_carrier, h]
    have h1 : S ∈ A ↔ T ∈ A := by rw [hA, mem_preimage, mem_preimage, e]
    by_cases h2 : S ∈ A
    · rw [hF, indicator_of_mem h2, indicator_of_mem (h1.mp h2)]; rfl
    · rw [hF, indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (h1.mpr h3)]
  set b : Plane → ℝ≥0∞ := fun w => ∫⁻ S, F (S.shift w) ∂P with hb
  have hb1 : ∀ w, b w ≤ 1 := fun w => by
    refine (lintegral_mono fun S => hF1 _).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have hbt : ∀ w, b w ≠ ⊤ := fun w => ne_top_of_le_ne_top ENNReal.one_ne_top (hb1 w)
  have hmid : ∀ w v, 2 * (b w).toReal ≤ (b (w + v)).toReal + (b (w - v)).toReal := by
    intro w v
    have h1 := midpoint hn hm hβ (hP.shift w) hFm hF1 (Nat.cast_nonneg M) hloc v
    have e : ∀ g : Config → ℝ≥0∞, ∫⁻ S, g S ∂P.map (Config.shift w) = ∫⁻ S, g (S.shift w) ∂P :=
      fun g => lintegral_map_equiv g (shiftEquiv w)
    rw [e, e, e] at h1
    simp only [Config.shift_shift, ← sub_eq_add_neg] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hbt (w + v), hbt (w - v)⟩) h1
    rw [ENNReal.toReal_add (hbt _) (hbt _), ENNReal.toReal_mul] at h2
    simpa using h2
  have hconst := const_of_midpoint (a := fun w => (b w).toReal)
    (fun w => by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb1 w)) hmid z
  have hbz : b z = b 0 := (ENNReal.toReal_eq_toReal_iff' (hbt z) (hbt 0)).mp hconst
  have e1 : P.map (Config.shift z) A = b z := by
    rw [← lintegral_indicator_one hAm, lintegral_map hFm (Config.measurable_shift' z)]
  have e2 : P A = b 0 := by
    rw [← lintegral_indicator_one hAm, hb]
    simp only [Config.shift_zero]
    rfl
  rw [e1, e2, hbz]

end LJ.Exp
