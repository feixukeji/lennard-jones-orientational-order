import LJExp.SuperBox
import LJLocal.GibbsDefect
import LJLocal.GenBase

/-!
# Lower bounds for the defective particles

Theorem 1.8, lower bounds.  With probability at least one half the weighted exterior count is
bounded, and then the normalising integral of a fixed square is at most `e^{Cβ}`.  The conditional
probability of a single particle, in the central unit square, is at least `c e^{-Cβ}`.  This
particle has no neighbours and is defective for every `R > 0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local
open OAI.SharpPlanar (hexNat)

variable {m n β μ : ℝ} {P : Measure Config}

/-! ### Consequences of the exponential moments -/

lemma intPt_zero : intPt (0 : ℤ × ℤ) = 0 := by ext i; fin_cases i <;> simp [intPt]

lemma cell_zero : cell 0 = Local.square 0 1 := by rw [cell, intPt_zero]

lemma density_eq (P : Measure Config) : density P = ∫⁻ S, cnt S 0 ∂P := by
  unfold density cnt; rw [cell_zero]

/-- The mean of the weighted counts is bounded, uniformly for `β ≥ 1`. -/
theorem mean_Tf_le (hn : 2 < n) (hm : n < m) {M : ℝ} (hM : 0 ≤ M) : ∃ B : ℝ, 0 < B ∧
    ∀ (β μ : ℝ) (P : Measure Config), 1 ≤ β → |μ| ≤ M → IsGibbs m n β μ P → ∀ i,
      ∫⁻ S, Tf n S i ∂P ≤ ENNReal.ofReal B := by
  obtain ⟨θ, C, hθ, hC, h⟩ := exp_counts hn hm hM
  set p : ℝ := 1 + m / 2 with hp
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < p - 1 by rw [hp]; linarith)).eventually_ge_atTop ((θ + C) / θ))
  set A := max A₀ 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  refine ⟨A + C / θ, by positivity, fun β μ P hβ hμ hP i => ?_⟩
  haveI := hP.prob
  have hβ0 : 0 < β := by linarith
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ A + θ⁻¹ * Real.exp (-(C * β)) * Real.exp (θ * β * t ^ p) := by
    intro t ht
    have hpos : 0 ≤ θ⁻¹ * Real.exp (-(C * β)) * Real.exp (θ * β * t ^ p) := by positivity
    rcases le_total t A with h1 | h1
    · linarith
    · have ht0 : 0 < t := by linarith
      have h2 := hA₀ t ((le_max_left _ _).trans h1)
      rw [div_le_iff₀ hθ] at h2
      have h3 : t ^ p = t ^ (p - 1) * t := by
        conv_rhs => rw [← Real.rpow_one t, ← Real.rpow_mul ht0.le, one_mul, ← Real.rpow_add ht0]
        congr 1; ring
      have h4 : θ * t ≤ θ * t ^ p - C := by
        have := mul_le_mul_of_nonneg_right h2 ht0.le
        rw [h3]; nlinarith
      have h5 : θ * t ≤ -(C * β) + θ * β * t ^ p := by
        have h6 : 0 ≤ θ * t := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h4 hβ0.le]
      have h7 : θ * t ≤ Real.exp (-(C * β)) * Real.exp (θ * β * t ^ p) := by
        rw [← Real.exp_add]
        have := Real.add_one_le_exp (-(C * β) + θ * β * t ^ p)
        linarith
      have h8 : t ≤ θ⁻¹ * (Real.exp (-(C * β)) * Real.exp (θ * β * t ^ p)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hθ]; linarith
      rw [← mul_assoc] at h8
      linarith
  have hpt : ∀ᵐ S ∂P, Tf n S i ≤ ENNReal.ofReal A + ENNReal.ofReal (θ⁻¹ * Real.exp (-(C * β))) *
      ENNReal.ofReal (Real.exp (θ * β * (Tf n S i).toReal ^ p)) := by
    filter_upwards [Tf_ne_top hn hm hP i] with S hS
    conv_lhs => rw [← ENNReal.ofReal_toReal hS]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (key _ ENNReal.toReal_nonneg)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add_right (mul_le_mul_right (h β μ P hβ0 hμ hP i) _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have : Real.exp (-(C * β)) * Real.exp (C * β) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ = A + θ⁻¹ * C * (Real.exp (-(C * β)) * Real.exp (C * β)) := by ring
    _ = _ := by rw [this]; field_simp

/-- The weighted count is bounded with probability at least one half. -/
theorem half_le (hn : 2 < n) (hm : n < m) {M : ℝ} (hM : 0 ≤ M) : ∃ A : ℝ, 0 < A ∧
    ∀ (β μ : ℝ) (P : Measure Config), 1 ≤ β → |μ| ≤ M → IsGibbs m n β μ P →
      2⁻¹ ≤ P {S | Tf n S 0 ≤ ENNReal.ofReal A} := by
  obtain ⟨B, hB, h⟩ := mean_Tf_le hn hm hM
  refine ⟨2 * B, by positivity, fun β μ P hβ hμ hP => ?_⟩
  haveI := hP.prob
  have hms : MeasurableSet {S | Tf n S 0 ≤ ENNReal.ofReal (2 * B)} :=
    measurableSet_le (measurable_Tf n 0) measurable_const
  have h1 : P {S | Tf n S 0 ≤ ENNReal.ofReal (2 * B)}ᶜ ≤ 2⁻¹ := by
    have h2 := (mul_meas_ge_le_lintegral (μ := P) (measurable_Tf n 0) (ENNReal.ofReal (2 * B))).trans
      (h β μ P hβ hμ hP 0)
    have h3 : P {S | Tf n S 0 ≤ ENNReal.ofReal (2 * B)}ᶜ ≤
        P {S | ENNReal.ofReal (2 * B) ≤ Tf n S 0} :=
      measure_mono fun S hS =>
        (not_le.mp (show ¬ Tf n S 0 ≤ ENNReal.ofReal (2 * B) from hS)).le
    refine h3.trans ?_
    have h4 : ENNReal.ofReal B * (2 * P {S | ENNReal.ofReal (2 * B) ≤ Tf n S 0}) ≤
        ENNReal.ofReal B * 1 := by
      rw [mul_one, ← mul_assoc]
      refine le_trans (le_of_eq ?_) h2
      rw [ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal 2)]
      simp
    have h5 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hB).ne'
      ENNReal.ofReal_ne_top).mp h4
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact h5
  have h2 := prob_add_prob_compl (μ := P) hms
  have h3 : (1 : ℝ≥0∞) ≤ P {S | Tf n S 0 ≤ ENNReal.ofReal (2 * B)} + 2⁻¹ :=
    h2 ▸ add_le_add_right h1 _
  rw [← ENNReal.inv_two_add_inv_two] at h3
  exact (ENNReal.add_le_add_iff_right (by simp)).mp h3

/-! ### The isolated particle -/

lemma V_nonpos (hn : 2 < n) (hm : n < m) {r : ℝ} (hr : 1 ≤ r) : Gen.V m n r ≤ 0 := by
  have h1 : r ^ (-m) ≤ r ^ (-n) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have h2 : 0 < r ^ (-n) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 0 < r ^ (-m) := Real.rpow_pos_of_pos (by linarith) _
  unfold Gen.V
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)

/-- One particle, in the central unit square, and no other particle in the square. -/
def Single (L : ℕ) (S : Config) : Prop := S.meas (box L) = 1 ∧ S.meas (cell 0) = 1

lemma measurableSet_Single (L : ℕ) : MeasurableSet {S | Single L S} :=
  ((Config.measurable_meas_set (B := fun _ => box L) measurable_id
    (measurable_snd (measurableSet_box L)))
    (measurableSet_singleton 1)).inter
  (measurable_cnt 0 (measurableSet_singleton 1))

lemma meas_singleton {S : Config} {x : Plane} (hx : x ∈ S.1) : S.meas {x} = 1 := by
  rw [S.meas_apply (measurableSet_singleton x), inter_eq_left.mpr (singleton_subset_iff.mpr hx),
    Measure.count_singleton]

/-- The isolated particle is defective. -/
lemma defect_of_single (hn : 2 < n) (hm : n < m) {L : ℕ} (hL : 5 / 2 * Gen.spacing m n ≤ L)
    {ℓ R ε : ℝ} (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 2 * Gen.spacing m n) (hR : 0 < R) {S : Config}
    (hS : Single L S) : 1 ≤ S.meas {x | x ∈ Local.square 0 1 ∧ DefectAt m n ℓ R ε S x} := by
  have ha := Gen.spacing_pos hn hm
  set a := Gen.spacing m n with haa
  obtain ⟨x, hxS, hx0⟩ := (S.meas_ne_zero_iff (cell 0)).mp (by rw [hS.2]; exact one_ne_zero)
  have hxb : x ∈ box L := cell_zero_subset L hx0
  rw [← meas_singleton hxS]
  refine measure_mono (singleton_subset_iff.mpr ⟨cell_zero ▸ hx0, hxS, ?_⟩)
  rintro ⟨Q, π, h1, -⟩
  -- the neighbour with label `(1, 0)`
  have hp : ‖triPoint a (1, 0)‖ = a := by
    rw [norm_triPoint ha.le, show hexNat (1, 0) = 1 from by decide]; simp
  have h2 := h1 (1, 0) (by rw [hp]; linarith)
  dsimp only at h2
  have h3 : ‖Q (triPoint a (1, 0))‖ = a := by rw [Q.norm_map, hp]
  set y := π (1, 0) with hy
  have h4 : ‖(a / ℓ) • (y : Plane) - (a / ℓ) • x - Q (triPoint a (1, 0))‖ ≤ a / 4 :=
    h2.trans (min_le_right _ _)
  have h5 : (a / ℓ) • (y : Plane) - (a / ℓ) • x = (a / ℓ) • ((y : Plane) - x) := (smul_sub _ _ _).symm
  rw [h5] at h4
  have hal : 0 < a / ℓ := by positivity
  have h6 : ‖(a / ℓ) • ((y : Plane) - x)‖ = a / ℓ * ‖(y : Plane) - x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hal.le]
  have h7 : 3 / 4 * a ≤ a / ℓ * ‖(y : Plane) - x‖ := by
    have := norm_sub_norm_le (Q (triPoint a (1, 0))) ((a / ℓ) • ((y : Plane) - x))
    rw [norm_sub_rev, h3, h6] at this
    linarith
  have h8 : a / ℓ * ‖(y : Plane) - x‖ ≤ 5 / 4 * a := by
    have := norm_sub_norm_le ((a / ℓ) • ((y : Plane) - x)) (Q (triPoint a (1, 0)))
    rw [h3, h6] at this
    linarith
  have hyx : (y : Plane) ≠ x := by
    intro h
    rw [h, sub_self, norm_zero, mul_zero] at h7
    linarith
  have h9 : ‖(y : Plane) - x‖ ≤ L := by
    have e : a / ℓ * ‖(y : Plane) - x‖ = a * (‖(y : Plane) - x‖ / ℓ) := by ring
    rw [e, mul_comm (5 / 4 : ℝ)] at h8
    have h10 := le_of_mul_le_mul_left h8 ha
    rw [div_le_iff₀ hℓ] at h10
    linarith
  have hyb : (y : Plane) ∈ box L := by
    rw [mem_box']
    intro i
    have h10 := (abs_coord_le ((y : Plane) - x) i).trans h9
    have e : ((y : Plane) - x) i = (y : Plane) i - x i := rfl
    rw [e, abs_le] at h10
    have h11 := hx0 i
    rw [intPt_zero] at h11
    have e0 : (0 : Plane) i = 0 := rfl
    rw [e0, zero_add] at h11
    constructor <;> linarith [h10.1, h10.2, h11.1, h11.2]
  have h10 : S.meas ({x} ∪ {(y : Plane)}) = 1 + 1 := by
    rw [measure_union (disjoint_singleton.mpr hyx.symm) (measurableSet_singleton _),
      meas_singleton hxS, meas_singleton y.2]
  have h11 : S.meas ({x} ∪ {(y : Plane)}) ≤ S.meas (box L) :=
    measure_mono (union_subset (singleton_subset_iff.mpr hxb) (singleton_subset_iff.mpr hyb))
  rw [h10, hS.1] at h11
  norm_num at h11

/-- The conditional weight of the isolated particle. -/
lemma single_weight (hn : 2 < n) (hm : n < m) (hβ : 0 ≤ β) {L : ℕ} (hL : 1 ≤ L) (S : Config) :
    ENNReal.ofReal (Real.exp (-(2 * L + 1) ^ 2)) * ENNReal.ofReal (Real.exp (β * μ)) ≤
      poissonInt (box L) (fun _ x => gWeight m n β μ (S.out (box L)) x *
        {S | Single L S}.indicator 1 ((S.out (box L)).add x)) := by
  set ξ := S.out (box L) with hξ
  have hw : ∀ x ∈ univ.pi (fun _ : Fin 1 => cell 0), ENNReal.ofReal (Real.exp (β * μ)) ≤
      gWeight m n β μ ξ x * {S | Single L S}.indicator 1 (ξ.add x) := by
    intro x hx
    have hx0 : ∀ i, x i ∈ cell 0 := fun i => hx i (mem_univ i)
    have hxb : ∀ i, x i ∈ box L := fun i => cell_zero_subset L (hx0 i)
    have hxi : Function.Injective x := Function.injective_of_subsingleton x
    have hs : Single L (ξ.add x) := by
      have h1 : (ξ.add x).meas (box L) = 1 := by
        have := S.meas_add (measurableSet_box L) hxi hxb
        simpa using this
      refine ⟨h1, le_antisymm (h1 ▸ measure_mono (cell_zero_subset L)) ?_⟩
      have hmem : x 0 ∈ (ξ.add x).1 := Or.inl ⟨0, rfl⟩
      rw [← meas_singleton hmem]
      exact measure_mono (singleton_subset_iff.mpr (hx0 0))
    rw [indicator_of_mem (show ξ.add x ∈ {S | Single L S} from hs), Pi.one_apply, mul_one]
    unfold gWeight
    split_ifs with h
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h1 : Gen.energy m n x = 0 := by simp [Gen.energy]
      have h2 : ∑ i, ∑' y : ξ.1, Gen.V m n (dist (x i) y.1) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ => tsum_nonpos fun y => V_nonpos hn hm ?_
        by_contra hlt
        rw [not_le] at hlt
        refine y.2.2 (mem_box'.mpr fun k => ?_)
        have h3 := abs_coord_le (x i - y.1) k
        rw [← dist_eq_norm] at h3
        have e : (x i - y.1) k = x i k - y.1 k := rfl
        rw [e] at h3
        have h4 := abs_le.mp (h3.trans hlt.le)
        have h5 := hx0 i k
        rw [intPt_zero] at h5
        have e0 : (0 : Plane) k = 0 := rfl
        rw [e0, zero_add] at h5
        have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
        have h6 : |x i k - y.1 k| < 1 := lt_of_le_of_lt h3 hlt
        have h7 := abs_lt.mp h6
        constructor <;> linarith [h7.1, h7.2, h5.1, h5.2]
      rw [h1]
      simp only [Nat.cast_one, mul_one]
      nlinarith
    · exact le_top
  unfold poissonInt
  rw [volume_box, ENNReal.toReal_ofReal (by positivity)]
  refine mul_le_mul_right (le_trans ?_ (ENNReal.le_tsum 1)) _
  have h1 : ENNReal.ofReal (Real.exp (β * μ)) ≤ ∫⁻ x in univ.pi (fun _ : Fin 1 => box L),
      gWeight m n β μ ξ x * {S | Single L S}.indicator 1 (ξ.add x) := by
    refine le_trans ?_ (lintegral_mono_set (pi_mono fun _ _ => cell_zero_subset L))
    refine le_trans (le_of_eq ?_) (setLIntegral_mono'
      (MeasurableSet.univ_pi fun _ => measurableSet_cell 0) hw)
    rw [setLIntegral_const, volume_pi_pi]
    simp [cell, volume_square]
  simpa using h1

/-- Theorem 1.8, lower bounds. -/
theorem defectLower : DefectLower := by
  intro m n hn hm μ₁ μ₂ _ h12 R ε hR hε
  have ha := Gen.spacing_pos hn hm
  set M : ℝ := max |μ₁| |μ₂| with hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨A, hA, hhalf⟩ := half_le hn hm hM0
  obtain ⟨B, hB, hmean⟩ := mean_Tf_le hn hm hM0
  set L : ℕ := ⌈5 / 2 * Gen.spacing m n⌉₊ + 1 with hL
  have hL1 : 1 ≤ L := by rw [hL]; omega
  have hLa : 5 / 2 * Gen.spacing m n ≤ L := by
    rw [hL]; push_cast
    linarith [Nat.le_ceil (5 / 2 * Gen.spacing m n)]
  obtain ⟨C, hC, hpart⟩ := partG_box_le hn hm L A M hA.le hM0
  set c₀ : ℝ := Real.exp (-(2 * L + 1) ^ 2) / 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨c₀ / max B 1, C + M + 1, 1, by positivity, by positivity, one_pos, fun β hβ μ hμ P hP ℓ hℓ hℓ2 => ?_⟩
  haveI := hP.prob
  have hβ0 : 0 ≤ β := by linarith
  have hμM : |μ| ≤ M := abs_le_max_abs_abs hμ.1 hμ.2
  -- the probability of the isolated particle
  have hmain : ENNReal.ofReal (c₀ * Real.exp (-(C + M + 1) * β)) ≤ defectDensity m n ℓ R ε P := by
    have h1 : ∫⁻ S, {S | Single L S}.indicator 1 S ∂P ≤ defectDensity m n ℓ R ε P := by
      refine lintegral_mono fun S => ?_
      by_cases hS : Single L S
      · rw [indicator_of_mem (show S ∈ {S | Single L S} from hS)]
        exact defect_of_single hn hm hLa hℓ hℓ2 hR hS
      · rw [indicator_of_notMem (show S ∉ {S | Single L S} from hS)]; exact zero_le
    refine le_trans ?_ h1
    have hf : Measurable ({S | Single L S}.indicator (1 : Config → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_Single L)
    rw [hP.dlr (intPt (-(L : ℤ), -(L : ℤ))) (2 * L + 1) (by positivity) _ hf]
    set K : ℝ≥0∞ := (ENNReal.ofReal (Real.exp (C * β)))⁻¹ *
      (ENNReal.ofReal (Real.exp (-(2 * L + 1) ^ 2)) * ENNReal.ofReal (Real.exp (β * μ))) with hK
    have hG : MeasurableSet {S | Tf n S 0 ≤ ENNReal.ofReal A} :=
      measurableSet_le (measurable_Tf n 0) measurable_const
    have h2 : ∫⁻ S, {S | Tf n S 0 ≤ ENNReal.ofReal A}.indicator (fun _ => K) S ∂P ≤
        ∫⁻ S, (partG m n β μ (box L) (S.out (box L)))⁻¹ *
          poissonInt (box L) (fun _ x => gWeight m n β μ (S.out (box L)) x *
            {S | Single L S}.indicator 1 ((S.out (box L)).add x)) ∂P := by
      refine lintegral_mono fun S => ?_
      by_cases hS : Tf n S 0 ≤ ENNReal.ofReal A
      · rw [indicator_of_mem (show S ∈ {S | Tf n S 0 ≤ ENNReal.ofReal A} from hS)]
        have hout : Tf n (S.out (box L)) 0 ≤ ENNReal.ofReal A := by
          refine le_trans (ENNReal.tsum_le_tsum fun j => mul_le_mul_right ?_ _) hS
          unfold cnt
          rw [S.meas_out (measurableSet_box L)]
          exact Measure.restrict_apply_le _ _
        exact mul_le_mul' (ENNReal.inv_le_inv.mpr (hpart β μ hβ0 hμM _ hout))
          (single_weight hn hm hβ0 hL1 S)
      · rw [indicator_of_notMem (show S ∉ {S | Tf n S 0 ≤ ENNReal.ofReal A} from hS)]
        exact zero_le
    refine le_trans ?_ h2
    rw [lintegral_indicator_const hG]
    refine le_trans ?_ (mul_le_mul_right (hhalf β μ P hβ hμM hP) _)
    have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [hK, e2, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(C + M + 1) * β) ≤ (Real.exp (C * β))⁻¹ * Real.exp (β * μ) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [neg_abs_le μ]
    calc c₀ * Real.exp (-(C + M + 1) * β) ≤ c₀ * ((Real.exp (C * β))⁻¹ * Real.exp (β * μ)) :=
          mul_le_mul_of_nonneg_left h3 hc₀0.le
      _ = _ := by rw [hc₀]; ring
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  have hle : c₀ / max B 1 * Real.exp (-(C + M + 1) * β) ≤ c₀ * Real.exp (-(C + M + 1) * β) :=
    mul_le_mul_of_nonneg_right (div_le_self hc₀0.le hB1) (Real.exp_pos _).le
  refine ⟨(ENNReal.ofReal_le_ofReal hle).trans hmain, le_trans ?_ hmain⟩
  have hd : density P ≤ ENNReal.ofReal (max B 1) := by
    rw [density_eq]
    exact ((lintegral_mono fun S => cnt_le_Tf n S 0).trans (hmean β μ P hβ hμM hP 0)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  refine (mul_le_mul_right hd _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end LJ.Exp
