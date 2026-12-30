import Orient.Couple.Step
import Orient.Couple.Moments

/-! First variation and a square-integrable upper bound for rejection rates. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}

def rate (K : Vec d → ℝ) (v : Vec d) (t : ℝ) (x : Vec d) :=
  (accept K (t • v) x - 1) / t

def drift (K : Vec d → ℝ) (v x : Vec d) :=
  min 0 (- fderiv ℝ K x v)

lemma tendsto_rate (hk : SmoothEnergy K) (v x : Vec d) :
    Tendsto (fun t => rate K v t x) (𝓝[>] 0) (𝓝 (drift K v x)) := by
  have hx : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hK : HasDerivAt (fun t : ℝ => K (x + t • v)) (fderiv ℝ K x v) 0 :=
    (hk.1.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by simp)
  have h := ((hK.const_sub (K x)).exp).tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, sub_self, Real.exp_zero, one_mul, smul_eq_mul,
    ← div_eq_inv_mul] at h
  apply ((tendsto_const_nhds (x := (0:ℝ))).min h).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  unfold rate accept
  by_cases he : 1 ≤ Real.exp (K x - K (x + t • v))
  · rw [min_eq_left he, sub_self, zero_div, min_eq_left (div_nonneg (sub_nonneg.mpr he) ht'.le)]
  · rw [min_eq_right (not_le.mp he).le, min_eq_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp he).le) ht'.le)]

lemma tendsto_accept (hk : SmoothEnergy K) (v x : Vec d) :
    Tendsto (fun t : ℝ => accept K (t • v) x) (𝓝[>] 0) (𝓝 1) := by
  have := hk.1.continuous
  have hc : Continuous fun t : ℝ => accept K (t • v) x := by unfold accept; fun_prop
  simpa [accept] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma rate_bound (hk : SmoothEnergy K) (hp : Boltzmann K P) (v : Vec d) :
    ∃ g, MemLp g 2 P ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, |rate K v t x| ≤ g x := by
  have := hp.1
  obtain ⟨b,hb,h⟩ := taylor_upper hk
  refine ⟨fun x => |fderiv ℝ K x v| + b * ‖v‖^2,
    (score_L2 hk hp v).abs.add (memLp_const _), ?_⟩
  rintro t ⟨ht,ht'⟩ x
  rw [rate, abs_div, abs_of_pos ht, abs_of_nonpos (sub_nonpos.mpr (accept_mem _ _ _).2),
    div_le_iff₀ ht]
  have he := h x (t • v)
  rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] at he
  have hu : b * (t^2 * ‖v‖^2) ≤ b * (t * ‖v‖^2) := by
    gcongr
    exact pow_le_of_le_one ht.le ht' (by decide)
  unfold accept
  rw [neg_sub, sub_le_comm]
  refine le_min (sub_le_self _ (by positivity)) ?_
  linarith [Real.add_one_le_exp (K x - K (x + t • v)),
    mul_le_mul_of_nonneg_left (le_abs_self (fderiv ℝ K x v)) ht.le]

lemma drift_sub (K : Vec d → ℝ) (v x : Vec d) :
    drift K (-v) x - drift K v x = fderiv ℝ K x v := by
  simp only [drift, map_neg, neg_neg]
  rcases le_total (fderiv ℝ K x v) 0 with h|h
  · rw [min_eq_right h, min_eq_left (neg_nonneg.mpr h), sub_zero]
  · rw [min_eq_left h, min_eq_right (neg_nonpos.mpr h), zero_sub, neg_neg]

end Orient.Couple
