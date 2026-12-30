import LJLocal.SoftRate
import LJ.Gen.Rep

/-!
# Local crystallization for general exponents, at spacing `aLJ`

The excess for a potential `A s^{-p} - B s^{-q}` controls the number of particles that are not
hexagonal.  The constants of the single members of the one-parameter family are not uniform; one of
the sets on which they are bounded has positive outer measure, and this suffices.
-/

open MeasureTheory Set
open scoped Real

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat)

/-- Normalised squared distances of a configuration with spacing `a`. -/
noncomputable def sq (a : ℝ) {N : ℕ} (x : Fin N → Plane) (i j : Fin N) : ℝ :=
  ‖x i - x j‖ ^ 2 / a ^ 2

lemma sq_nonneg' (a : ℝ) {N : ℕ} (x : Fin N → Plane) (i j : Fin N) : 0 ≤ sq a x i j := by
  unfold sq; positivity

lemma sq_pos {a : ℝ} (ha : 0 < a) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x)
    (i j : Fin N) (h : i ≠ j) : 0 < sq a x i j := by
  have : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (hx e))
  unfold sq; positivity

/-- The excess for every member of the family is nonnegative. -/
theorem dphi_nonneg {a : ℝ} (ha : 0 < a) {N : ℕ} (x : Fin N → Plane) (τ : ℝ) (hτ : 0 < τ) :
    0 ≤ dphi (sq a x) τ := by
  classical
  obtain ⟨P, hP⟩ := exists_tauPair hτ
  have h1 := Local.psd_pair P hP.g_nonneg (fun _ => 1) (fun i => (a * Real.sqrt b)⁻¹ • x i)
  have hb := b_pos
  have e : ∀ i j, b * ‖(a * Real.sqrt b)⁻¹ • x j - (a * Real.sqrt b)⁻¹ • x i‖ ^ 2 = sq a x i j := by
    intro i j
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow,
      Real.sq_sqrt hb.le, norm_sub_rev]
    unfold sq; field_simp
  simp only [e, one_mul] at h1
  have h2 : ∑ i, ∑ j, P.f (sq a x i j) =
      (∑ i, ∑ j ∈ Finset.univ.erase i, P.f (sq a x i j)) + N * P.f 0 := by
    have : ∀ i, ∑ j, P.f (sq a x i j) = (∑ j ∈ Finset.univ.erase i, P.f (sq a x i j)) + P.f 0 := by
      intro i
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      congr 2; simp [sq]
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h3 : ∑ i, ∑ j ∈ Finset.univ.erase i, P.f (sq a x i j) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, phi τ (sq a x i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases (sq_nonneg' a x i j).eq_or_lt with h | h
    · rw [← h]; exact hP.at_zero.le
    · exact hP.le _ h
  rw [h2, hP.f_zero] at h1
  unfold dphi
  linarith

lemma continuousOn_Th (j : ℕ) : ContinuousOn (Th j) (Ioi 0) := fun u hu =>
  (hasDerivAt_Th j hu).continuousAt.continuousWithinAt

lemma continuousOn_dphi {N : ℕ} (s : Fin N → Fin N → ℝ) : ContinuousOn (dphi s) (Ioi 0) := by
  have hM : ContinuousOn Mt (Ioi 0) := continuousOn_id.mul (continuousOn_Th 1)
  have hM' : ContinuousOn Mt' (Ioi 0) :=
    (continuousOn_Th 1).sub (continuousOn_id.mul (continuousOn_Th 2))
  have hne : ∀ u ∈ Ioi (0 : ℝ), Mt u ≠ 0 := fun u hu => (Mt_pos hu).ne'
  have c1 : ContinuousOn (fun u => -(Mt' u / Mt u ^ 2)) (Ioi 0) :=
    (hM'.div (hM.pow 2) fun u hu => pow_ne_zero 2 (hne u hu)).neg
  have c2 : ContinuousOn (fun u => -(1 / Mt u)) (Ioi 0) := (continuousOn_const.div hM hne).neg
  have c3 : ∀ r : ℝ, ContinuousOn (fun u => phi u r) (Ioi 0) := fun r => by
    unfold phi ef
    exact (c1.add (c2.mul continuousOn_const)).mul (by fun_prop)
  have c4 : ContinuousOn (fun u => ∑' p : NZ, phi u (hexNat p.1)) (Ioi 0) :=
    ((c1.mul (continuousOn_Th 0)).add (c2.mul (continuousOn_Th 1))).congr fun u hu => tsum_phi hu
  unfold dphi
  exact (((continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => c3 _).sub
    (continuousOn_const.mul c4)).div_const 2)

lemma FX_sub {N : ℕ} (s : Fin N → Fin N → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    IntervalIntegrable (dphi s) volume α β ∧ ∫ τ in α..β, dphi s τ = FX s β - FX s α := by
  have hsub : uIcc α β ⊆ Ioi 0 := by
    rw [uIcc_of_le hαβ]; exact fun u hu => lt_of_lt_of_le hα hu.1
  have h1 : IntervalIntegrable (dphi s) volume α β :=
    ((continuousOn_dphi s).mono hsub).intervalIntegrable
  exact ⟨h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hasDerivAt_FX s (hsub hu)) h1⟩

namespace Local

/-- For `τ ≥ κ` the excess is the one of the corresponding bounded potential. -/
lemma soft_excess_eq {τ : ℝ} {D : Soft} (h1 : D.U = LJ.phi τ)
    (h2 : D.P.f 0 = -∑' p : NZ, LJ.phi τ (hexNat p.1)) {N : ℕ} {x : Fin N → Plane}
    (hx : Function.Injective x) : Soft.excess D x = dphi (sq aLJ x) τ := by
  classical
  have h3 : ∑ i, ∑ j, Soft.uz D (x i - x j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, LJ.phi τ (sq aLJ x i j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Finset.sum_erase Finset.univ (a := i) (f := fun j => Soft.uz D (x i - x j))
      (by rw [sub_self, Soft.uz_zero])).symm.trans (Finset.sum_congr rfl fun j hj => ?_)
    rw [Soft.uz_ne D (sub_ne_zero.mpr fun e => Finset.ne_of_mem_erase hj (hx e).symm), h1]
    rfl
  unfold Soft.excess Soft.energy Soft.eS dphi
  rw [h3, h2]; ring

open Classical in
/-- For general exponents all but `O(θ⁻² δ)` particles are `θ`-hexagonal. -/
theorem card_nonhex_gen (L : PowPair) : ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 50 →
    ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      ((Finset.univ.filter fun i => ¬ Hexagonal θ x i).card : ℝ) ≤
        K * (θ ^ 2)⁻¹ * L.exc (sq aLJ x) := by
  have ha := aLJ_pos
  obtain ⟨α, β, c, hα, hαβ, hβ, hc, hexc⟩ := exc_ge L
  have hkap : kappa ≤ 4 := by
    unfold kappa
    rw [div_le_iff₀ b_pos]
    have h1 := Real.pi_lt_d4
    have h2 : 866 / 1000 ≤ b := by nlinarith [b_sq, b_pos]
    linarith
  -- the constants of the single potentials
  have hK : ∀ τ : ℝ, ∃ K : ℝ, 0 < K ∧ (α ≤ τ → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 50 →
      ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
        ((Finset.univ.filter fun i => ¬ Hexagonal θ x i).card : ℝ) ≤
          K * (θ ^ 2)⁻¹ * dphi (sq aLJ x) τ) := by
    intro τ
    by_cases hτ : α ≤ τ
    · obtain ⟨D, h1, h2⟩ := Soft.exists_of_kappa_le (hkap.trans (hα.trans hτ))
      obtain ⟨K, hK, h⟩ := Soft.card_nonhex_le D
      exact ⟨K, hK, fun _ θ h3 h4 N x hx => by rw [← soft_excess_eq h1 h2 hx]; exact h θ h3 h4 N x hx⟩
    · exact ⟨1, one_pos, fun h => absurd h hτ⟩
  choose K hK0 hK1 using hK
  -- a set of positive outer measure on which they are bounded
  set T : ℕ → Set ℝ := fun k => {τ | τ ∈ Ioc α β ∧ K τ ≤ k} with hT
  have hcover : Ioc α β ⊆ ⋃ k, T k := fun τ hτ => by
    obtain ⟨k, hk⟩ := exists_nat_ge (K τ)
    exact mem_iUnion.mpr ⟨k, hτ, hk⟩
  obtain ⟨k, hk⟩ : ∃ k, volume (T k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := measure_mono_null hcover (measure_iUnion_null h)
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hTsub : T k ⊆ Ioc α β := fun τ hτ => hτ.1
  have hfin : volume (T k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hTsub)
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  set v := (volume (T k)).toReal with hv
  have hv0 : 0 < v := ENNReal.toReal_pos hk hfin
  have hk0 : (0 : ℝ) < k := by
    obtain ⟨τ, hτ⟩ : (T k).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, measure_empty] at hk; exact hk rfl
    exact (hK0 τ).trans_le hτ.2
  refine ⟨k / (c * v), by positivity, fun θ hθ hθ1 N x hx => ?_⟩
  set n : ℝ := ((Finset.univ.filter fun i => ¬ Hexagonal θ x i).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hd0 := dphi_nonneg ha x
  have h1 := hexc N (sq aLJ x) (sq_pos ha hx) hd0
  obtain ⟨h2, h3⟩ := FX_sub (sq aLJ x) (by linarith : 0 < α) hαβ.le
  rw [← h3, intervalIntegral.integral_of_le hαβ.le] at h1
  have h4 : IntegrableOn (dphi (sq aLJ x)) (Ioc α β) := h2.1
  set l : ℝ := n * θ ^ 2 / k with hl
  have hTl : T k ⊆ {τ | l ≤ dphi (sq aLJ x) τ} ∩ Ioc α β := by
    intro τ hτ
    refine ⟨?_, hτ.1⟩
    have h5 := hK1 τ hτ.1.1.le θ hθ hθ1 N x hx
    have h6 : 0 ≤ dphi (sq aLJ x) τ := hd0 τ (by linarith [hτ.1.1])
    have h7 : n ≤ k * (θ ^ 2)⁻¹ * dphi (sq aLJ x) τ :=
      h5.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hτ.2 (by positivity)) h6)
    change l ≤ _
    rw [hl, div_le_iff₀ hk0]
    calc n * θ ^ 2 ≤ k * (θ ^ 2)⁻¹ * dphi (sq aLJ x) τ * θ ^ 2 :=
          mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by field_simp
  have h5 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Ioc α β))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ =>
      hd0 τ (by linarith [hτ.1]))) h4 l
  have h6 : v ≤ (volume.restrict (Ioc α β)).real {τ | l ≤ dphi (sq aLJ x) τ} := by
    rw [Measure.real, Measure.restrict_apply' measurableSet_Ioc, hv]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right))
      (measure_mono hTl)
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hl0 : 0 ≤ l := by positivity
  have h7 : c * (l * v) ≤ L.exc (sq aLJ x) :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h6 hl0).trans h5) hc.le).trans h1
  calc n = k / (c * v) * (θ ^ 2)⁻¹ * (c * (l * v)) := by rw [hl]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

end Local

end LJ
