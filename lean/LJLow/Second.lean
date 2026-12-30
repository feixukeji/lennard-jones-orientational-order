import LJLow.Expand

/-!
# Second differences of the frozen and of the free energy

The symmetric second differences of the energies around a crystal are at most the quadratic form `qS`, up to
errors which are cubic in the size of the displacements, or proportional to the boundary, or small if the
spacing of the crystal is close to `ℓ`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ

/-- Decay along a crystal of larger spacing. -/
lemma dcy_spacing {r a ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) (ha : ℓ ≤ a) (p : Site) :
    dcy r (triPoint a p) ≤ dcy r (triPoint ℓ p) := by
  have ha0 : 0 < a := hℓ.trans_le ha
  have h1 : triPoint a p = (a / ℓ) • triPoint ℓ p := by
    rw [← triPoint_scale]; congr 1; field_simp
  have h2 : ‖triPoint ℓ p‖ ≤ ‖triPoint a p‖ := by
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hℓ).mpr ha)
  unfold dcy
  have h3 := norm_nonneg (triPoint ℓ p)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

include hn hm hℓ

/-- The pairs of a finite crystal of spacing `a ≥ ℓ / 2`. -/
lemma pair_second : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), ℓ / 2 ≤ a → ∀ (S : Finset Site) (u : S → Plane) (ω : ℝ),
    (∀ i, ‖u i‖ ≤ ω) → ω ≤ ℓ / 16 →
    ∑ i : S, ∑ j : S, (Gen.V m n ‖triPoint a (i.1 - j.1) + (u i - u j)‖ + Gen.V m n ‖triPoint a (i.1 - j.1) - (u i - u j)‖ -
      2 * Gen.V m n ‖triPoint a (i.1 - j.1)‖) ≤
      ∑ i : S, ∑ j : S, bf (HV m n (triPoint a (i.1 - j.1))) (u i - u j) (u i - u j) + C * S.card * ω ^ 3 := by
  classical
  have hℓ2 : 0 < ℓ / 2 := by positivity
  obtain ⟨C, hC, h1⟩ := V_second hn hm hℓ2
  obtain ⟨K, hK, h2⟩ := exists_dcy_bound hℓ2 hn
  refine ⟨C * 8 * K, by positivity, fun a ha S u ω hu hω => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hu ⟨s₀, hs₀⟩)
  have ha0 : 0 < a := by linarith
  have hd : ∀ i j : S, ‖u i - u j‖ ≤ 2 * ω := fun i j => (norm_sub_le _ _).trans (by linarith [hu i, hu j])
  have h3 : ∀ i j : S, Gen.V m n ‖triPoint a (i.1 - j.1) + (u i - u j)‖ + Gen.V m n ‖triPoint a (i.1 - j.1) - (u i - u j)‖ -
      2 * Gen.V m n ‖triPoint a (i.1 - j.1)‖ ≤ bf (HV m n (triPoint a (i.1 - j.1))) (u i - u j) (u i - u j) +
        C * 8 * ω ^ 3 * dcy n (triPoint (ℓ / 2) i.1 - triPoint (ℓ / 2) j.1) := fun i j => by
    have h0 : 0 ≤ C * 8 * ω ^ 3 * dcy n (triPoint (ℓ / 2) i.1 - triPoint (ℓ / 2) j.1) :=
      mul_nonneg (by positivity) (dcy_pos _ _).le
    by_cases hij : i = j
    · subst hij
      rw [sub_self, sub_self, triPoint_zero', add_zero, sub_zero, bf_zero_left]
      rw [sub_self] at h0 ⊢
      linarith
    · have hne : i.1 - j.1 ≠ 0 := sub_ne_zero.mpr fun h => hij (Subtype.ext h)
      have h4 := h1 (triPoint a (i.1 - j.1)) (u i - u j) (ha.trans (norm_triPoint_pos ha0 hne))
        ((hd i j).trans (by linarith))
      refine h4.trans (add_le_add le_rfl ?_)
      rw [← triPoint_sub']
      calc C * dcy n (triPoint a (i.1 - j.1)) * ‖u i - u j‖ ^ 3 ≤
            C * dcy n (triPoint (ℓ / 2) (i.1 - j.1)) * (2 * ω) ^ 3 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (dcy_spacing (by linarith) hℓ2 ha _) hC)
                (pow_le_pow_left₀ (norm_nonneg _) (hd i j) 3) (by positivity) (mul_nonneg hC (dcy_pos _ _).le)
        _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h3 i j).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  have h4 : ∀ i : S, ∑ j : S, C * 8 * ω ^ 3 * dcy n (triPoint (ℓ / 2) i.1 - triPoint (ℓ / 2) j.1) ≤ C * 8 * ω ^ 3 * K :=
    fun i => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (h2 (triPoint (ℓ / 2) i.1))) (by positivity)
      rw [Finset.sum_coe_sort S fun j => dcy n (triPoint (ℓ / 2) i.1 - triPoint (ℓ / 2) j)]
      exact (summable_dcy hℓ2 hn _).sum_le_tsum _ fun _ _ => (dcy_pos _ _).le
  refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

/-- The interaction with the frozen sites. -/
lemma frozen_part : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset Site) (u : S → Plane) (ω : ℝ), (∀ i, ‖u i‖ ≤ ω) → ω ≤ ℓ / 16 →
    ∑ i : S, ((∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 + u i - triPoint ℓ p.1‖) +
      (∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - u i - triPoint ℓ p.1‖) -
      2 * ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖) ≤
      ∑ i : S, ∑' p : {p : Site // p ∉ S}, bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i) + C * S.card * ω ^ 3 := by
  classical
  obtain ⟨C, hC, h1⟩ := V_second hn hm hℓ
  obtain ⟨K, hK, h2⟩ := exists_dcy_bound hℓ hn
  refine ⟨C * K, by positivity, fun S u ω hu hω => ?_⟩
  have h3 : ∀ i : S, (∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 + u i - triPoint ℓ p.1‖) +
      (∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - u i - triPoint ℓ p.1‖) -
      2 * ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖ ≤
      ∑' p : {p : Site // p ∉ S}, bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i) + C * K * ω ^ 3 := fun i => by
    have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hu i)
    have s1 : ∀ z, Summable fun p : {p : Site // p ∉ S} => Gen.V m n ‖z - triPoint ℓ p.1‖ := fun z =>
      (summable_V hn hm hℓ z).subtype _
    have s2 : Summable fun p : {p : Site // p ∉ S} => bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i) := by
      have := ((Equiv.subLeft i.1).summable_iff (f := fun z => bf (HV m n (triPoint ℓ z)) (u i) (u i))).mpr
        (summable_bf hn hm hℓ (u i) (u i))
      exact this.subtype _
    have s3 : Summable fun p : {p : Site // p ∉ S} => C * ω ^ 3 * dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) :=
      ((summable_dcy hℓ hn _).subtype _).mul_left _
    have h4 : (∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 + u i - triPoint ℓ p.1‖) +
        (∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - u i - triPoint ℓ p.1‖) -
        2 * ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖ =
        ∑' p : {p : Site // p ∉ S}, (Gen.V m n ‖triPoint ℓ i.1 + u i - triPoint ℓ p.1‖ +
          Gen.V m n ‖triPoint ℓ i.1 - u i - triPoint ℓ p.1‖ - 2 * Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖) := by
      rw [← tsum_mul_left, ← (s1 _).tsum_add (s1 _), ← ((s1 _).add (s1 _)).tsum_sub ((s1 _).mul_left 2)]
    have h5 : ∑' p : {p : Site // p ∉ S}, C * ω ^ 3 * dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) ≤ C * K * ω ^ 3 := by
      rw [tsum_mul_left]
      have h6 : ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) ≤ K := by
        refine le_trans ?_ (h2 (triPoint ℓ i.1))
        rw [tsum_notMem (summable_dcy hℓ hn (triPoint ℓ i.1)) S]
        linarith [Finset.sum_nonneg fun (s : S) (_ : s ∈ Finset.univ) =>
          (dcy_pos n (triPoint ℓ i.1 - triPoint ℓ s.1)).le]
      calc C * ω ^ 3 * _ ≤ C * ω ^ 3 * K := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    rw [h4]
    refine le_trans ?_ (add_le_add le_rfl h5)
    rw [← s2.tsum_add s3]
    refine Summable.tsum_le_tsum (fun p => ?_) (((s1 _).add (s1 _)).sub ((s1 _).mul_left 2)) (s2.add s3)
    have hne : i.1 - p.1 ≠ 0 := sub_ne_zero.mpr fun h => p.2 (h ▸ i.2)
    have h7 := h1 (triPoint ℓ (i.1 - p.1)) (u i) (norm_triPoint_pos hℓ hne) ((hu i).trans (by linarith))
    rw [triPoint_sub'] at h7 ⊢
    rw [show triPoint ℓ i.1 + u i - triPoint ℓ p.1 = triPoint ℓ i.1 - triPoint ℓ p.1 + u i by abel,
      show triPoint ℓ i.1 - u i - triPoint ℓ p.1 = triPoint ℓ i.1 - triPoint ℓ p.1 - u i by abel]
    refine h7.trans (add_le_add le_rfl ?_)
    calc C * dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) * ‖u i‖ ^ 3 ≤
          C * dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) * ω ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu i) 3) (mul_nonneg hC (dcy_pos _ _).le)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

/-- **The second difference of the frozen energy.** -/
theorem frozen_second : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset Site) (u : S → Plane) (ω : ℝ), (∀ i, ‖u i‖ ≤ ω) → ω ≤ ℓ / 16 →
    HB m n ℓ S (sites ℓ S + u) + HB m n ℓ S (sites ℓ S - u) - 2 * HB m n ℓ S (sites ℓ S) ≤
      qS m n ℓ S u + C * S.card * ω ^ 3 := by
  obtain ⟨C₁, hC₁, h1⟩ := pair_second hn hm hℓ
  obtain ⟨C₂, hC₂, h2⟩ := frozen_part hn hm hℓ
  refine ⟨C₁ + C₂, by positivity, fun S u ω hu hω => ?_⟩
  have h3 := h1 ℓ (by linarith) S u ω hu hω
  have h4 := h2 S u ω hu hω
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h3 h4
  have e1 : ∀ i j : S, (sites ℓ S + u) i - (sites ℓ S + u) j = triPoint ℓ (i.1 - j.1) + (u i - u j) := fun i j => by
    rw [triPoint_sub']; simp only [Pi.add_apply, sites]; abel
  have e2 : ∀ i j : S, (sites ℓ S - u) i - (sites ℓ S - u) j = triPoint ℓ (i.1 - j.1) - (u i - u j) := fun i j => by
    rw [triPoint_sub']; simp only [Pi.sub_apply, sites]; abel
  have e3 : ∀ i j : S, sites ℓ S i - sites ℓ S j = triPoint ℓ (i.1 - j.1) := fun i j => by
    rw [triPoint_sub']; rfl
  unfold HB qS
  simp only [e1, e2, e3]
  simp only [Pi.add_apply, Pi.sub_apply, sites]
  have hc : 0 ≤ C₁ * S.card * ω ^ 3 := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    · have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hu ⟨s₀, hs₀⟩)
      positivity
  linarith

end

/-! ### Free crystals -/

/-- The energy of a free configuration. -/
noncomputable def HF (m n : ℝ) {ι : Type*} [Fintype ι] (x : ι → Plane) : ℝ :=
  1 / 2 * ∑ i, ∑ j, Gen.V m n ‖x i - x j‖

lemma continuousAt_HV (m n : ℝ) {v : Plane} (hv : v ≠ 0) (i j : Fin 2) : ContinuousAt (fun v => HV m n v i j) v := by
  have h0 : ‖v‖ ^ 2 ≠ 0 := by positivity
  have h1 : ContinuousAt (fun v : Plane => ‖v‖ ^ 2) v := (continuous_norm.pow 2).continuousAt
  have hc := fun i => (continuous_coord i).continuousAt (x := v)
  have key : ∀ p : ℝ, ContinuousAt (fun v => pH p v i j) v := fun p => by
    unfold pH
    exact (h1.rpow_const (Or.inl h0)).mul ((continuousAt_const.mul (continuousAt_const.div h1 h0)).add
      (continuousAt_const.mul (((hc i).mul (hc j)).div (h1.pow 2) (pow_ne_zero 2 h0))))
  unfold HV
  exact ((continuousAt_const.mul (key _)).sub (continuousAt_const.mul (key _))).div_const _

/-- The distance of the Hessians for two spacings. -/
noncomputable def dHV (m n ℓ a : ℝ) (z : Site) : ℝ :=
  ∑ i, ∑ j, |HV m n (triPoint a z) i j - HV m n (triPoint ℓ z) i j|

lemma dHV_nonneg (m n ℓ a : ℝ) (z : Site) : 0 ≤ dHV m n ℓ a z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma bf_diff (m n ℓ a : ℝ) (z : Site) (ζ : Plane) :
    bf (HV m n (triPoint a z)) ζ ζ ≤ bf (HV m n (triPoint ℓ z)) ζ ζ + ‖ζ‖ ^ 2 * dHV m n ℓ a z := by
  rw [← sub_le_iff_le_add', ← bf_sub_mat]
  unfold bf dHV
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, Matrix.sub_apply]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [pow_two]
  exact mul_le_mul (Ker.abs_coord_le ζ i) (Ker.abs_coord_le ζ j) (abs_nonneg _) (norm_nonneg _)

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

include hn hm hℓ

lemma dHV_bound : ∃ g : Site → ℝ, Summable g ∧ ∀ a, ℓ / 2 ≤ a → ∀ z, dHV m n ℓ a z ≤ g z := by
  have hℓ2 : 0 < ℓ / 2 := by positivity
  obtain ⟨C, hC, h⟩ := HV_bound hn hm hℓ2
  refine ⟨fun z => 8 * C * dcy n (triPoint (ℓ / 2) z), (summable_dcy_zero hℓ2 hn).mul_left _, fun a ha z => ?_⟩
  have h1 : ∀ a, ℓ / 2 ≤ a → ∀ i j, |HV m n (triPoint a z) i j| ≤ C * dcy n (triPoint (ℓ / 2) z) := fun a ha i j => by
    by_cases hz : z = 0
    · subst hz
      rw [triPoint_zero', HV_zero hn hm]
      simp only [Matrix.zero_apply, abs_zero]
      exact mul_nonneg hC (dcy_pos _ _).le
    · exact (h _ (ha.trans (norm_triPoint_pos (by linarith) hz)) i j).trans
        (mul_le_mul_of_nonneg_left (dcy_spacing (by linarith) hℓ2 ha z) hC)
  have h2 : ∀ i j, |HV m n (triPoint a z) i j - HV m n (triPoint ℓ z) i j| ≤ 2 * (C * dcy n (triPoint (ℓ / 2) z)) :=
    fun i j => (abs_sub _ _).trans (by linarith [h1 a ha i j, h1 ℓ (by linarith) i j])
  unfold dHV
  simp only [Fin.sum_univ_two]
  linarith [h2 0 0, h2 0 1, h2 1 0, h2 1 1]

lemma summable_dHV {a : ℝ} (ha : ℓ / 2 ≤ a) : Summable (dHV m n ℓ a) := by
  obtain ⟨g, hg, h⟩ := dHV_bound hn hm hℓ
  exact Summable.of_nonneg_of_le (dHV_nonneg _ _ _ _) (h a ha) hg

/-- The Hessians depend continuously on the spacing. -/
lemma tendsto_dHV : Tendsto (fun a => ∑' z, dHV m n ℓ a z) (𝓝 ℓ) (𝓝 0) := by
  obtain ⟨g, hg, h⟩ := dHV_bound hn hm hℓ
  have h0 : (0 : ℝ) = ∑' _ : Site, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence hg (fun z => ?_) ?_
  · have h1 : ∀ i j, Tendsto (fun a => |HV m n (triPoint a z) i j - HV m n (triPoint ℓ z) i j|) (𝓝 ℓ) (𝓝 0) :=
      fun i j => by
        by_cases hz : z = 0
        · subst hz; simp [triPoint_zero']
        · have h2 : Tendsto (fun a : ℝ => triPoint a z) (𝓝 ℓ) (𝓝 (triPoint ℓ z)) := by
            have h3 : ∀ a : ℝ, triPoint a z = a • triPoint 1 z := fun a => by
              rw [← triPoint_scale, mul_one]
            have h5 : Tendsto (fun a : ℝ => a • triPoint 1 z) (𝓝 ℓ) (𝓝 (ℓ • triPoint 1 z)) :=
              (continuous_id.smul continuous_const).tendsto _
            rw [← h3 ℓ] at h5
            exact h5.congr fun a => (h3 a).symm
          have h4 := ((continuousAt_HV m n (triPoint_ne_zero hℓ hz) i j).tendsto.comp h2).sub_const
            (HV m n (triPoint ℓ z) i j)
          rw [sub_self] at h4
          simpa using h4.abs
    unfold dHV
    have h2 := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => h1 i j
    simpa using h2
  · filter_upwards [lt_mem_nhds (show ℓ / 2 < ℓ by linarith)] with a ha z
    rw [Real.norm_of_nonneg (dHV_nonneg _ _ _ _ _)]
    exact h a ha.le z

/-- **The second difference of the free energy of a crystal of spacing `a`.** -/
theorem free_second : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), ℓ / 2 ≤ a → ∀ (S : Finset Site) (c : Plane) (u : S → Plane) (ω : ℝ),
    (∀ i, ‖u i‖ ≤ ω) → ω ≤ ℓ / 16 →
    HF m n (fun i : S => c + triPoint a i.1 + u i) + HF m n (fun i : S => c + triPoint a i.1 - u i) -
      2 * HF m n (fun i : S => c + triPoint a i.1) ≤
      qS m n ℓ S u + C * S.card * ω ^ 3 + 2 * ω ^ 2 * S.card * ∑' z, dHV m n ℓ a z + C * ω ^ 2 * bdS n ℓ S := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := pair_second hn hm hℓ
  obtain ⟨C₂, hC₂, h2⟩ := HV_bound hn hm hℓ
  refine ⟨C₁ + 4 * C₂, by positivity, fun a ha S c u ω hu hω => ?_⟩
  have h3 := h1 a ha S u ω hu hω
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
  have e1 : ∀ i j : S, c + triPoint a i.1 + u i - (c + triPoint a j.1 + u j) = triPoint a (i.1 - j.1) + (u i - u j) :=
    fun i j => by rw [triPoint_sub']; abel
  have e2 : ∀ i j : S, c + triPoint a i.1 - u i - (c + triPoint a j.1 - u j) = triPoint a (i.1 - j.1) - (u i - u j) :=
    fun i j => by rw [triPoint_sub']; abel
  have e3 : ∀ i j : S, c + triPoint a i.1 - (c + triPoint a j.1) = triPoint a (i.1 - j.1) :=
    fun i j => by rw [triPoint_sub']; abel
  -- comparison of the Hessians
  have h4 : ∑ i : S, ∑ j : S, bf (HV m n (triPoint a (i.1 - j.1))) (u i - u j) (u i - u j) ≤
      ∑ i : S, ∑ j : S, bf (HV m n (triPoint ℓ (i.1 - j.1))) (u i - u j) (u i - u j) +
        4 * ω ^ 2 * S.card * ∑' z, dHV m n ℓ a z := by
    have h5 : ∀ i : S, ∑ j : S, bf (HV m n (triPoint a (i.1 - j.1))) (u i - u j) (u i - u j) ≤
        ∑ j : S, bf (HV m n (triPoint ℓ (i.1 - j.1))) (u i - u j) (u i - u j) + 4 * ω ^ 2 * ∑' z, dHV m n ℓ a z := fun i => by
      have h6 : ∀ j : S, bf (HV m n (triPoint a (i.1 - j.1))) (u i - u j) (u i - u j) ≤
          bf (HV m n (triPoint ℓ (i.1 - j.1))) (u i - u j) (u i - u j) + 4 * ω ^ 2 * dHV m n ℓ a (i.1 - j.1) := fun j => by
        refine (bf_diff m n ℓ a _ _).trans (add_le_add le_rfl ?_)
        refine mul_le_mul_of_nonneg_right ?_ (dHV_nonneg _ _ _ _ _)
        have h7 : ‖u i - u j‖ ≤ 2 * ω := (norm_sub_le _ _).trans (by linarith [hu i, hu j])
        calc ‖u i - u j‖ ^ 2 ≤ (2 * ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h7 2
          _ = _ := by ring
      refine (Finset.sum_le_sum fun j _ => h6 j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← tsum_site_sub (dHV m n ℓ a) i.1, Finset.sum_coe_sort S fun j => dHV m n ℓ a (i.1 - j)]
      have h8 : Summable fun p : Site => dHV m n ℓ a (i.1 - p) :=
        ((Equiv.subLeft i.1).summable_iff (f := dHV m n ℓ a)).mpr (summable_dHV hn hm hℓ ha)
      exact h8.sum_le_tsum _ fun _ _ => dHV_nonneg _ _ _ _ _
    refine (Finset.sum_le_sum fun i _ => h5 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  -- the terms with the other sites
  have h5 : -(∑ i : S, ∑' p : {p : Site // p ∉ S}, bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i)) ≤
      4 * C₂ * ω ^ 2 * bdS n ℓ S := by
    unfold bdS
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have s2 : Summable fun p : {p : Site // p ∉ S} => bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i) := by
      have := ((Equiv.subLeft i.1).summable_iff (f := fun z => bf (HV m n (triPoint ℓ z)) (u i) (u i))).mpr
        (summable_bf hn hm hℓ (u i) (u i))
      exact this.subtype _
    rw [← tsum_neg, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun p => ?_) s2.neg (((summable_dcy hℓ hn _).subtype _).mul_left _)
    have hne : i.1 - p.1 ≠ 0 := sub_ne_zero.mpr fun h => p.2 (h ▸ i.2)
    have h6 := bf_le (h2 (triPoint ℓ (i.1 - p.1)) (norm_triPoint_pos hℓ hne)) (u i)
    have h7 := (abs_le.mp h6).1
    rw [triPoint_sub'] at h7 ⊢
    have h8 : 0 ≤ 4 * (C₂ * dcy n (triPoint ℓ i.1 - triPoint ℓ p.1)) := by
      have := (dcy_pos n (triPoint ℓ i.1 - triPoint ℓ p.1)).le
      positivity
    have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2) h8
    linarith
  unfold HF
  simp only [e1, e2, e3]
  have hc : 0 ≤ C₁ * S.card * ω ^ 3 ∧ 0 ≤ C₂ * S.card * ω ^ 3 := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    · have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hu ⟨s₀, hs₀⟩)
      constructor <;> positivity
  have hd : 0 ≤ C₁ * ω ^ 2 * bdS n ℓ S := mul_nonneg (by positivity) (bdS_nonneg n ℓ S)
  unfold qS
  linarith [hc.1, hc.2]

end

end LJ.Low