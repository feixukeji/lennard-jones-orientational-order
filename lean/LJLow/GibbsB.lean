import LJLow.GibbsA
import LJLocal.GenPoint

/-!
# Gibbs states for general exponents: the second moment
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace LJ.Low.GB

open LJ LJ.Local LJ.LowStatement

variable {m n : ℝ} {D : ℝ}

/-- The exponent between `2` and `n`. -/
noncomputable def qn (n : ℝ) : ℝ := (n + 2) / 2

lemma qn_gt (hn : 2 < n) : 2 < qn n := by unfold qn; linarith
lemma qn_lt (hn : 2 < n) : qn n < n := by unfold qn; linarith

section attraction
variable (hD : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖) (hD0 : 0 < D)
include hD hD0

lemma inter_ge {ξ : Config} {x : Plane} (h : nbr D n ξ x ≠ ⊤) : -(nbr D n ξ x).toReal ≤ ∑' y : ξ.1, Gen.V m n (dist x y.1) := by
  unfold nbr at h ⊢
  rw [ξ.lintegral_meas] at h ⊢
  have hp : ∀ y : ξ.1, 0 ≤ D * dcy n (x - y) := fun y => mul_nonneg hD0.le (dcy_pos _ _).le
  have hs : Summable fun y : ξ.1 => D * dcy n (x - y) := (ENNReal.summable_toReal h).congr fun y => ENNReal.toReal_ofReal (hp y)
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, tsum_congr fun y : ξ.1 => ENNReal.toReal_ofReal (hp y), ← tsum_neg]
  by_cases hV : Summable fun y : ξ.1 => Gen.V m n (dist x y.1)
  · refine hs.neg.tsum_le_tsum (fun y => ?_) hV
    rw [dist_eq_norm]; exact hD _
  · rw [tsum_eq_zero_of_not_summable hV, tsum_neg, neg_nonpos]
    exact tsum_nonneg hp

lemma outer_ge {N : ℕ} {x : Fin N → Plane} {ξ : Config} (h : ∑ i, nbr D n ξ (x i) ≠ ⊤) :
    -(∑ i, nbr D n ξ (x i)).toReal ≤ outerV m n x ξ := by
  have h1 : ∀ i, nbr D n ξ (x i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top h (Finset.single_le_sum (f := fun i => nbr D n ξ (x i)) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [ENNReal.toReal_sum fun i _ => h1 i, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => inter_ge hD hD0 (h1 i)

end attraction

/-- The attraction of the points near the origin. -/
lemma nbr_le_grid (hn : 2 < n) (hD0 : 0 < D) {s : ℝ} (hs : 0 < s) (hs1 : 2 * s ≤ 1) (ξ : Config) {x : Plane} (hx : ‖x‖ ≤ 1) :
    nbr D n ξ x ≤ ENNReal.ofReal (D * (2 ^ qn n * 2 ^ qn n)) * ∑' r, psi (qn n) s r * gridN s ξ r := by
  have hq : 0 ≤ qn n := by linarith [qn_gt hn]
  unfold nbr
  refine (lintegral_le_grid ξ.meas hs (c := fun r => ENNReal.ofReal (D * (2 ^ qn n * 2 ^ qn n)) * psi (qn n) s r) fun r y hy => ?_).trans (le_of_eq ?_)
  · unfold psi
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : dcy (qn n) (x - y) ≤ 2 ^ qn n * dcy (qn n) y := by
      rw [← dcy_neg _ y]
      exact dcy_near hq (by rwa [sub_neg_eq_add, sub_add_cancel])
    have h2 : dcy (qn n) y ≤ 2 ^ qn n * dcy (qn n) (s • intPt r) := dcy_near hq ((mem_square_norm hy).trans hs1)
    have h3 := dcy_mono (qn_lt hn).le (x - y)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h3.trans (h1.trans ?_)) hD0.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun r => mul_assoc _ _ _

/-! ### The repulsion in a small square -/

lemma V_big (hn : 2 < n) (hm : n < m) (A : ℝ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → A * r ^ (-n) ≤ Gen.V m n r := by
  have hmn : 0 < m - n := by linarith
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (m + (m - n) * A) / n ≤ r ^ (-(m - n)) := (tendsto_rpow_neg_nhdsGT_zero (show -(m - n) < 0 by linarith)).eventually_ge_atTop _
  obtain ⟨r₀, hr₀, h2⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).mp h1
  refine ⟨r₀, hr₀, fun r hr hr1 => ?_⟩
  have h3 : (m + (m - n) * A) / n ≤ r ^ (-(m - n)) := h2 ⟨hr, hr1⟩
  rw [div_le_iff₀ (by linarith)] at h3
  unfold Gen.V
  rw [le_div_iff₀ hmn]
  have h4 : r ^ (-m) = r ^ (-(m - n)) * r ^ (-n) := by rw [← Real.rpow_add hr]; congr 1; ring
  have h5 : 0 < r ^ (-n) := Real.rpow_pos_of_pos hr _
  have h6 := mul_le_mul_of_nonneg_right h3 h5.le
  rw [h4]; linarith

lemma energy_ge_small {s v₀ : ℝ} (hV : ∀ r, 0 < r → r ≤ 2 * s → v₀ ≤ Gen.V m n r) {N : ℕ} {x : Fin N → Plane}
    (hxi : Function.Injective x) (hx : ∀ i, x i ∈ Local.square 0 s) : v₀ * ((N : ℝ) ^ 2 - N) / 2 ≤ Gen.energy m n x := by
  have h1 := Gen.sum_offdiag_eq_two_energy (m := m) (n := n) x
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else v₀) ≤ ∑ i, ∑ j, if i = j then (0 : ℝ) else Gen.V m n (dist (x i) (x j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      refine hV _ (dist_pos.mpr (hxi.ne h)) ?_
      rw [dist_eq_norm]; exact dist_square_le (hx i) (hx j)
  have h3 : ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else v₀) = v₀ * ((N : ℝ) ^ 2 - N) := by
    have : ∀ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else v₀) = N * v₀ - v₀ := by
      intro i
      have e : ∀ j : Fin N, (if i = j then (0 : ℝ) else v₀) = v₀ - if i = j then v₀ else 0 := by
        intro j; split_ifs <;> ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- The choice of the side of the small square. -/
structure Side (m n D μ s v₀ : ℝ) : Prop where
  pos : 0 < s
  small : 4 * s ≤ 1
  v0 : 0 ≤ v₀
  rep : ∀ r, 0 < r → r ≤ 2 * s → v₀ ≤ Gen.V m n r
  big : 4 * (3 / 2 * (D * (2 ^ qn n * 2 ^ qn n)) * (gPsi (qn n) s).toReal + |μ|) ≤ v₀

lemma exists_side (hn : 2 < n) (hm : n < m) (hD0 : 0 < D) (μ : ℝ) : ∃ s v₀ : ℝ, Side m n D μ s v₀ := by
  have hq := qn_gt hn
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑' r : ℤ × ℤ, dcy (qn n) (intPt r) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact tsum_nonneg fun r => (dcy_pos _ _).le
  obtain ⟨B, hB⟩ : ∃ B, B = D * (2 ^ qn n * 2 ^ qn n) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * (3 / 2 * B * Y + |μ|) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨r₀, hr₀, h⟩ := V_big hn hm (A * 2 ^ n)
  obtain ⟨s, hs⟩ : ∃ s, s = min (1 / 4) (r₀ / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 4 := by rw [hs]; exact min_le_left _ _
  have hs2 : 2 * s ≤ r₀ := by rw [hs]; linarith [min_le_right (1 / 4) (r₀ / 2)]
  have hsn : 1 ≤ s ^ (-n) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 (by linarith) (by linarith)
  have h1 := gPsi_toReal_le hq hs0 (by linarith : s ≤ 1)
  rw [← hY] at h1
  have h2 : s ^ (-qn n) ≤ s ^ (-n) := Real.rpow_le_rpow_of_exponent_ge hs0 (by linarith) (by linarith [qn_lt hn])
  refine ⟨s, A * s ^ (-n), hs0, by linarith, by positivity, fun r hr hr2 => ?_, ?_⟩
  · refine le_trans ?_ (h r hr (hr2.trans hs2))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    have h3 := Real.rpow_le_rpow_of_nonpos hr hr2 (show -n ≤ 0 by linarith)
    rw [Real.mul_rpow (by norm_num) hs0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_le_iff₀ (by positivity)] at h3
    exact h3
  · rw [← hB]
    have h3 : 3 / 2 * B * (gPsi (qn n) s).toReal ≤ 3 / 2 * B * Y * s ^ (-n) := by
      calc _ ≤ 3 / 2 * B * (s ^ (-qn n) * Y) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 3 / 2 * B * (s ^ (-n) * Y) := by gcongr
        _ = _ := by ring
    have h4 : |μ| * 1 ≤ |μ| * s ^ (-n) := mul_le_mul_of_nonneg_left hsn (abs_nonneg _)
    rw [hA]; linarith

/-- When the square contains many points, compared to its neighbours, the weight is at most `1`. -/
lemma boltz_le_one (hn : 2 < n) (hD : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖) (hD0 : 0 < D) {β μ s v₀ : ℝ} (hβ : 0 < β) (hs : Side m n D μ s v₀)
    {ξ : Config} {N : ℕ} {x : Fin N → Plane} (hxi : Function.Injective x) (hx : ∀ i, x i ∈ Local.square 0 s) (hN : 2 ≤ N)
    (hb : gPhi (qn n) s ξ ≤ 2 * gPsi (qn n) s * (N : ℝ≥0∞) ^ 2) : LowStatement.boltz m n β μ ξ x ≤ 1 := by
  have hs0 := hs.pos
  have hs1 := hs.small
  have hΨ := gPsi_ne_top (qn_gt hn) hs0 (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = D * (2 ^ qn n * 2 ^ qn n) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hv := hs.big
  rw [← hB] at hv
  have h1 : 2 * ∑ i, nbr D n ξ (x i) ≤ 3 * (ENNReal.ofReal B * (gPsi (qn n) s * (N : ℝ≥0∞) ^ 2)) := by
    calc 2 * ∑ i, nbr D n ξ (x i) ≤ 2 * ∑ _i : Fin N, ENNReal.ofReal B * ∑' r, psi (qn n) s r * gridN s ξ r := by
          refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
          rw [hB]
          refine nbr_le_grid hn hD0 hs0 (by linarith) ξ ?_
          have := mem_square_norm (hx i)
          rw [sub_zero] at this
          linarith
      _ = ENNReal.ofReal B * (2 * ((N : ℝ≥0∞) * ∑' r, psi (qn n) s r * gridN s ξ r)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ENNReal.ofReal B * (gPsi (qn n) s * (N : ℝ≥0∞) ^ 2 + 2 * gPsi (qn n) s * (N : ℝ≥0∞) ^ 2) :=
          mul_le_mul_right ((mul_grid_le _ s ξ N).trans (add_le_add_right hb _)) _
      _ = _ := by ring
  have ht : 3 * (ENNReal.ofReal B * (gPsi (qn n) s * (N : ℝ≥0∞) ^ 2)) ≠ ⊤ := by finiteness
  have h0 : ∑ i, nbr D n ξ (x i) ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top two_ne_zero] at h1
    exact ht (top_le_iff.mp h1)
  have h2 := outer_ge hD hD0 h0
  have h3 := ENNReal.toReal_mono ht h1
  have h4 : (3 * (ENNReal.ofReal B * (gPsi (qn n) s * (N : ℝ≥0∞) ^ 2))).toReal = 3 * (B * ((gPsi (qn n) s).toReal * (N : ℝ) ^ 2)) := by
    simp [ENNReal.toReal_ofReal hB0.le]
  rw [h4, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h3
  have h5 := energy_ge_small hs.rep hxi hx
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h6 : μ * N ≤ |μ| * (N : ℝ) ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self μ) (Nat.cast_nonneg (α := ℝ) N)
    have h8 := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith) (abs_nonneg μ)
    linarith
  have h7 := mul_le_mul_of_nonneg_right hv (show 0 ≤ (N : ℝ) ^ 2 / 4 by positivity)
  have h9 : v₀ * ((N : ℝ) ^ 2 / 4) ≤ v₀ * ((N : ℝ) ^ 2 - N) / 2 := by
    have := mul_le_mul_of_nonneg_left (show (N : ℝ) ^ 2 / 4 ≤ ((N : ℝ) ^ 2 - N) / 2 by nlinarith) hs.v0
    linarith
  unfold LowStatement.boltz
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
  have h10 : 0 ≤ Gen.energy m n x + outerV m n x ξ - μ * N := by linarith
  nlinarith

/-! ### The partition function -/

lemma partOut_ge (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) : ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) ≤ partOut m n β μ Λ ξ := by
  unfold partOut poissonInt
  refine le_mul_of_one_le_right zero_le ?_
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  have e : ∀ x : Fin 0 → Plane, LowStatement.boltz m n β μ ξ x = 1 := by
    intro x; simp [LowStatement.boltz, Gen.energy, outerV]
  simp only [e]
  rw [setLIntegral_one, Measure.volume_pi_eq_dirac]
  simp

/-- The contribution of the exceptional event. -/
noncomputable def badF (q s : ℝ) (S : Config) : ℝ≥0∞ :=
  open Classical in
  if gPhi q s (S.out (Local.square 0 s)) ≤ 2 * gPsi q s * S.meas (Local.square 0 s) ^ 2 ∧ 2 ≤ S.meas (Local.square 0 s) then
    S.meas (Local.square 0 s) ^ 2 else 0

lemma measurable_cnt (z : Plane) (s : ℝ) : Measurable fun S : Config => S.meas (Local.square z s) :=
  Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))

lemma measurable_badF (q s : ℝ) : Measurable (badF q s) := by
  have h1 := measurable_cnt 0 s
  have h2 : Measurable fun S : Config => gPhi q s (S.out (Local.square 0 s)) :=
    (measurable_gPhi q s).comp (Config.measurable_out (measurableSet_square _ _))
  unfold badF
  exact Measurable.ite ((measurableSet_le h2 ((h1.pow_const 2).const_mul _)).inter (measurableSet_le measurable_const h1)) (h1.pow_const 2) measurable_const

variable {β μ s v₀ : ℝ} {P : Measure Config}

lemma lintegral_badF_le (hn : 2 < n) (hD : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖) (hD0 : 0 < D) (hP : GibbsState m n β μ P) (hβ : 0 < β)
    (hs : Side m n D μ s v₀) : ∫⁻ S, badF (qn n) s S ∂P ≤ K1 := by
  have := hP.prob
  have hs0 := hs.pos
  have hs1 := hs.small
  have hΛ := measurableSet_square 0 s
  rw [hP.dlr 0 s hs0 _ (measurable_badF _ s)]
  have key : ∀ S : Config, (partOut m n β μ (Local.square 0 s) (S.out (Local.square 0 s)))⁻¹ *
      poissonInt (Local.square 0 s) (fun _ x => LowStatement.boltz m n β μ (S.out (Local.square 0 s)) x * badF (qn n) s ((S.out (Local.square 0 s)).add x)) ≤ K1 := by
    intro S
    set ξ := S.out (Local.square 0 s) with hξ
    set E := ENNReal.ofReal (Real.exp (-(volume (Local.square 0 s)).toReal)) with hE
    have h1 : poissonInt (Local.square 0 s) (fun _ x => LowStatement.boltz m n β μ ξ x * badF (qn n) s (ξ.add x)) ≤ E * K1 := by
      refine (poissonInt_mono_ae hΛ (g := fun k _ => (k : ℝ≥0∞) ^ 2) fun k => ?_).trans ?_
      · filter_upwards [Local.ae_injective k] with x hxi hx
        have e1 : (ξ.add x).out (Local.square 0 s) = ξ := Config.out_add hx
        have e2 : (ξ.add x).meas (Local.square 0 s) = k := S.meas_add hΛ hxi hx
        unfold badF
        rw [e1, e2]
        split_ifs with h
        · have hk : 2 ≤ k := by exact_mod_cast h.2
          calc _ ≤ 1 * (k : ℝ≥0∞) ^ 2 := mul_le_mul_left (boltz_le_one hn hD hD0 hβ hs hxi hx hk h.1) _
            _ = _ := one_mul _
        · rw [mul_zero]; exact zero_le
      · unfold poissonInt K1
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun k => ?_) _
        rw [setLIntegral_const, volume_pi_pi]
        have h2 : ∏ _i : Fin k, volume (Local.square 0 s) ≤ 1 := by
          refine Finset.prod_le_one fun i _ => ?_
          rw [volume_square 0 hs0.le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hs0.le (by linarith))
        have h3 : (k : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (4 ^ k) := by
          have : k ^ 2 ≤ 4 ^ k := by
            calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
              _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [ENNReal.ofReal_pow (by norm_num)]
          have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by simp
          rw [h4]; exact_mod_cast this
        calc (k.factorial : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) ^ 2 * ∏ _i : Fin k, volume (Local.square 0 s))
            ≤ (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (4 ^ k) * 1) := by gcongr
          _ = _ := by
              rw [mul_one, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
    calc _ ≤ E⁻¹ * (E * K1) := mul_le_mul' (ENNReal.inv_le_inv.mpr (partOut_ge m n β μ _ ξ)) h1
      _ = K1 := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top, one_mul]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The uniform bound for the truncated second moment. -/
lemma lintegral_secT_le (hn : 2 < n) (hD : ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖) (hD0 : 0 < D) (hG : GibbsState m n β μ P) (hP : Stationary P)
    (hβ : 0 < β) (hs : Side m n D μ s v₀) (k : ℕ) : ∫⁻ S, secT k s S ∂P ≤ 2 * (4 + K1) := by
  classical
  have := hP.prob
  have hs0 := hs.pos
  have hs1 := hs.small
  have hΨ := gPsi_ne_top (qn_gt hn) hs0 (by linarith : s ≤ 1)
  have hΨ0 := gPsi_ne_zero (qn n) s
  set Ψ := gPsi (qn n) s with hΨd
  have h2Ψ0 : 2 * Ψ ≠ 0 := mul_ne_zero two_ne_zero hΨ0
  have h2Ψ : 2 * Ψ ≠ ⊤ := by finiteness
  set m' := ∫⁻ S, secT k s S ∂P with hm
  have hmt : m' ≠ ⊤ := lintegral_secT_ne_top hP hs1 k
  have hpt : ∀ S : Config, secT k s S ≤ (4 + (2 * Ψ)⁻¹ * ∑' r, psi (qn n) s r * secT k s (S.shift (-(s • intPt r)))) + badF (qn n) s S := by
    intro S
    by_cases h : tmean S ≤ k
    · have e : ∀ r, secT k s (S.shift (-(s • intPt r))) = gridN s S r ^ 2 := by
        intro r; unfold secT
        rw [tmean_shift, ite_eq_left h, gridN_shift]
      simp only [e]
      unfold secT badF
      rw [ite_eq_left h]
      set N := S.meas (Local.square 0 s) with hN
      by_cases h2 : 2 ≤ N
      · by_cases h3 : gPhi (qn n) s (S.out (Local.square 0 s)) ≤ 2 * Ψ * N ^ 2
        · rw [ite_eq_left ⟨h3, h2⟩]; exact le_add_self
        · have h4 : 2 * Ψ * N ^ 2 ≤ ∑' r, psi (qn n) s r * gridN s S r ^ 2 := by
            refine (not_le.mp h3).le.trans (ENNReal.tsum_le_tsum fun r => ?_)
            gcongr
            exact gridN_out_le s S (measurableSet_square 0 s) r
          refine le_trans ?_ (le_add_right le_add_self)
          calc N ^ 2 = (2 * Ψ)⁻¹ * (2 * Ψ * N ^ 2) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel h2Ψ0 h2Ψ, one_mul]
            _ ≤ _ := mul_le_mul_right h4 _
      · refine le_trans ?_ (le_add_right (le_add_right le_rfl))
        calc N ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ zero_le (not_le.mp h2).le 2
          _ = 4 := by norm_num
    · unfold secT; rw [ite_eq_right h]; exact zero_le
  have hms : ∀ r, Measurable fun S : Config => psi (qn n) s r * secT k s (S.shift (-(s • intPt r))) :=
    fun r => ((measurable_secT k s).comp (Config.measurable_shift' _)).const_mul _
  have hsum : ∫⁻ S, ∑' r, psi (qn n) s r * secT k s (S.shift (-(s • intPt r))) ∂P = Ψ * m' := by
    rw [lintegral_tsum fun r => (hms r).aemeasurable, hΨd]
    unfold gPsi
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun r => ?_
    have hmr : Measurable fun S : Config => secT k s (S.shift (-(s • intPt r))) := (measurable_secT k s).comp (Config.measurable_shift' _)
    rw [lintegral_const_mul _ hmr, lintegral_shift hP (measurable_secT k s)]
  have h1 : m' ≤ (4 + K1) + m' / 2 := by
    calc m' ≤ ∫⁻ S, (4 + (2 * Ψ)⁻¹ * ∑' r, psi (qn n) s r * secT k s (S.shift (-(s • intPt r)))) + badF (qn n) s S ∂P := lintegral_mono hpt
      _ = (4 + (2 * Ψ)⁻¹ * (Ψ * m')) + ∫⁻ S, badF (qn n) s S ∂P := by
          rw [lintegral_add_right _ (measurable_badF _ s), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (Measurable.tsum hms), hsum]
      _ ≤ (4 + (2 * Ψ)⁻¹ * (Ψ * m')) + K1 := add_le_add_right (lintegral_badF_le hn hD hD0 hG hβ hs) _
      _ = _ := by
          have : (2 * Ψ)⁻¹ * (Ψ * m') = m' / 2 := by
            rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ENNReal.div_eq_inv_mul]
            calc 2⁻¹ * Ψ⁻¹ * (Ψ * m') = 2⁻¹ * (Ψ⁻¹ * Ψ) * m' := by ring
              _ = _ := by rw [ENNReal.inv_mul_cancel hΨ0 hΨ, mul_one]
          rw [this]; ring
  have h2 : m' / 2 ≤ 4 + K1 := by
    have h3 : m' / 2 + m' / 2 ≤ (4 + K1) + m' / 2 := by rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hmt two_ne_zero)).mp h3
  calc m' = 2 * (m' / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := mul_le_mul_right h2 _

/-- The number of points in a small square has a finite second moment. -/
theorem second_moment (hn : 2 < n) (hm : n < m) (hG : GibbsState m n β μ P) (hP : Stationary P) (hβ : 0 < β) :
    ∃ s : ℝ, 0 < s ∧ 4 * s ≤ 1 ∧ ∫⁻ S, S.meas (Local.square 0 s) ^ 2 ∂P ≠ ⊤ := by
  classical
  obtain ⟨D, hD0, hD⟩ := V_ge hn hm
  obtain ⟨s, v₀, hs⟩ := exists_side hn hm hD0 μ
  refine ⟨s, hs.pos, hs.small, ?_⟩
  have h1 : ∀ᵐ S ∂P, S.meas (Local.square 0 s) ^ 2 = ⨆ k, secT k s S := by
    filter_upwards [hG.tempered] with S hS
    have ht := tmean_lt_top hS
    refine le_antisymm ?_ (iSup_le fun k => ?_)
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt ht.ne
      refine le_trans (le_of_eq ?_) (le_iSup _ k)
      unfold secT; rw [ite_eq_left hk.le]
    · unfold secT; split_ifs
      · exact le_rfl
      · exact zero_le
  have hmono : ∀ S, Monotone fun k => secT k s S := by
    intro S k k' h
    simp only [secT]
    by_cases h1 : tmean S ≤ k
    · rw [ite_eq_left h1, ite_eq_left (h1.trans (Nat.cast_le.mpr h))]
    · rw [ite_eq_right h1]; exact zero_le
  rw [lintegral_congr_ae h1, lintegral_iSup (fun k => measurable_secT k s) fun k k' h S => hmono S h]
  refine ne_top_of_le_ne_top (b := 2 * (4 + K1)) ?_ (iSup_le fun k => lintegral_secT_le hn hD hD0 hG hP hβ hs k)
  have := K1_ne_top
  finiteness

end LJ.Low.GB