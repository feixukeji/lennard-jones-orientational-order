import Orient.Couple.Proposal
import Orient.Couple.Drift
import Orient.Couple.Tests

/-! On matching directions the proposal noises cancel to second order. -/
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Orient.Couple
variable {d e k : ℕ} {K : Vec d → ℝ} {L : Vec e → ℝ}
  {P : Measure (Vec d)} {Q : Measure (Vec e)} {J : Measure (Vec d × Vec e)}

private def errorProb (a b : ℝ) := a * (1-b) + (1-a) * b

private lemma errorProb_bound {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |errorProb a b| ≤ 2 := by
  have hx := mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
  have hy := mul_nonneg (sub_nonneg.mpr ha.2) hb.1
  unfold errorProb
  rw [abs_of_nonneg (add_nonneg hx hy)]
  nlinarith [ha.1, hb.1, ha.2, hb.2]

variable (K L) (A : Vec k →ₗᵢ[ℝ] Vec d) (B : Vec k →ₗᵢ[ℝ] Vec e)

private def increment (u v : Vec k) (t : ℝ) (z : Vec d × Vec e) :=
  2 * ⟪u,v⟫ * delta A B u z * (rate K (A v) t z.1 - rate L (B v) t z.2) +
    ⟪u,v⟫^2 * errorProb (accept K (t • A v) z.1) (accept L (t • B v) z.2)

private def variation (u v : Vec k) (t : ℝ) (z : Vec d × Vec e) :=
  (increment K L A B u v t z + increment K L A B u (-v) t z)/2

private lemma inc_eq (u v : Vec k) {t : ℝ} (ht : t ≠ 0) (z : Vec d × Vec e) :
    increment K L A B u v t z =
    (proposeAvg K L (t • A v) (t • B v) (quadTest A B u) z - quadTest A B u z) / t^2 := by
  simp only [increment, rate, errorProb, proposeAvg, avg, quadTest, delta, inner_add_right,
    real_inner_smul_right, A.inner_map_map, B.inner_map_map]
  field_simp
  ring

variable {K L}

private lemma limit_inc (hk : SmoothEnergy K) (hl : SmoothEnergy L)
    (u v : Vec k) (z : Vec d × Vec e) :
    Tendsto (fun t => increment K L A B u v t z) (𝓝[>] 0)
      (𝓝 (2 * ⟪u,v⟫ * delta A B u z * (drift K (A v) z.1 - drift L (B v) z.2))) := by
  have ha := tendsto_accept hk (A v) z.1
  have hb := tendsto_accept hl (B v) z.2
  have hr := (tendsto_rate hk (A v) z.1).sub (tendsto_rate hl (B v) z.2)
  have he := (ha.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hb)).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub ha).mul hb)
  simpa only [increment, errorProb, sub_self, mul_zero, zero_mul, add_zero] using!
    (hr.const_mul (2 * ⟪u,v⟫ * delta A B u z)).add (he.const_mul (⟪u,v⟫^2))

private lemma limit_var (hk : SmoothEnergy K) (hl : SmoothEnergy L)
    (u v : Vec k) (z : Vec d × Vec e) :
    Tendsto (fun t => variation K L A B u v t z) (𝓝[>] 0)
      (𝓝 (-⟪u,v⟫ * obs K L A B u v z)) := by
  have h := ((limit_inc A B hk hl u v z).add (limit_inc A B hk hl u (-v) z)).div_const 2
  simp only [inner_neg_right, map_neg] at h
  convert! h using 2
  unfold obs
  rw [← drift_sub, ← drift_sub L]
  ring

variable (hk : SmoothEnergy K) (hl : SmoothEnergy L)
  (hp : Boltzmann K P) (hq : Boltzmann L Q) (hj : Coupled P Q J)
include hk hl hp hq hj

private lemma inc_bound (u v : Vec k) :
    ∃ g, Integrable g J ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ z, |increment K L A B u v t z| ≤ g z := by
  obtain ⟨g,hg,hg'⟩ := rate_bound hk hp (A v)
  obtain ⟨h,hh,hh'⟩ := rate_bound hl hq (B v)
  have := hp.1
  have := prob_of_coupled hj
  have hi := (delta_L2 A B hk hl hp hq hj u).const_mul (2 * ⟪u,v⟫)
  have hi' := (hg.comp_measurePreserving (fst_mp hj)).add
    (hh.comp_measurePreserving (snd_mp hj))
  refine ⟨fun z => |2 * ⟪u,v⟫ * delta A B u z| * (g z.1 + h z.2) + ⟪u,v⟫^2 * 2,
    (hi.abs.integrable_mul hi').add (integrable_const _), fun t ht z => ?_⟩
  unfold increment
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (⟪u,v⟫^2), abs_of_nonneg (sq_nonneg ⟪u,v⟫)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (hg' t ht _) (hh' t ht _))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (errorProb_bound (accept_mem _ _ _) (accept_mem _ _ _))
      (sq_nonneg _))

private lemma limit_integral (u v : Vec k) :
    Tendsto (fun t => ∫ z, variation K L A B u v t z ∂J) (𝓝[>] 0)
      (𝓝 (-⟪u,v⟫ * ∫ z, obs K L A B u v z ∂J)) := by
  obtain ⟨g,hg,hg'⟩ := inc_bound A B hk hl hp hq hj u v
  obtain ⟨h,hh,hh'⟩ := inc_bound A B hk hl hp hq hj u (-v)
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => (g z + h z)/2)
  · filter_upwards with t
    have := hk.1.continuous
    have := hl.1.continuous
    unfold variation increment rate errorProb accept delta
    fun_prop
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht ht'
    have htime : t ∈ Ioc (0:ℝ) 1 := ⟨ht,le_of_lt ht'⟩
    refine Eventually.of_forall fun z => ?_
    rw [variation, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hg' t htime z) (hh' t htime z))) (by norm_num)
  · exact (hg.add hh).div_const 2
  · exact Eventually.of_forall (limit_var A B hk hl u v)

theorem generator (u v : Vec k) :
    Tendsto (fun t : ℝ =>
      ((∫ z, quadTest A B u z ∂update K L J (t • A v) (t • B v)) -
       (∫ z, quadTest A B u z ∂J)) / t^2) (𝓝[>] 0)
      (𝓝 (-⟪u,v⟫ * ∫ z, obs K L A B u v z ∂J)) := by
  apply (limit_integral A B hk hl hp hq hj u v).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' := (show 0 < t from ht).ne'
  have hc := controlled_quad A B hk hl hp hq u
  obtain ⟨hi,hj',he⟩ := update_integral hk.1.continuous hl.1.continuous hp hq hj
    (t • A v) (t • B v) hc
  have hf := hc.integrable hj
  simp only [variation, inc_eq A B (K := K) (L := L) u _ ht', map_neg, smul_neg]
  rw [integral_div, integral_add (f := fun z =>
    (proposeAvg K L (t • A v) (t • B v) (quadTest A B u) z - quadTest A B u z) / t^2)
    (g := fun z => (proposeAvg K L (-(t • A v)) (-(t • B v)) (quadTest A B u) z -
      quadTest A B u z) / t^2) ((hi.sub hf).div_const _) ((hj'.sub hf).div_const _),
    integral_div, integral_div, integral_sub hi hf, integral_sub hj' hf, he]
  ring

end Orient.Couple
