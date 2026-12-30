import Order.OffsetFibre
import Order.ReferenceSlope

noncomputable section
open LJ Real Filter Finset MeasureTheory Topology
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete FinVol

lemma mass_payment {N : ℕ} (hn : 0 < N) (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, 0 < startMass L ∧ startMass L ≤ startMass N ∧ startMass L*D ≤ ε := by
  have big : Tendsto (fun L : ℕ => 2*(L:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) |>.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  have limit : Tendsto startMass atTop (𝓝 0) := by
    change Tendsto (fun L : ℕ => 1/(2*(L:ℝ)^2)) atTop (𝓝 0)
    simp_rw [one_div]
    exact big.inv_tendsto_atTop
  have cost : Tendsto (fun L => startMass L*D) atTop (𝓝 0) := by
    simpa using limit.mul_const D
  filter_upwards [eventually_gt_atTop (0:ℕ),
    limit.eventually (gt_mem_nhds (show 0 < startMass N by unfold startMass; positivity)),
    cost.eventually (gt_mem_nhds he)] with L hL small pay
  exact ⟨by unfold startMass; positivity,small.le,pay.le⟩

lemma stress_payment {K M C d b n x : ℝ} (hm : 0 < M) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hn : 0 ≤ n) (hx : x ≤ M*d) (xn : 0 ≤ x) (pay : |K| * (M+1) ≤ C/8) :
    K*(x+b) ≤ C/8*(d+b+n) := by
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg xn hb)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right pay (by positivity)))
  linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg K),
    show 0 ≤ |K| * M*b by positivity,show 0 ≤ |K| * d by positivity,
    show 0 ≤ |K| * (M+1)*n by positivity]

lemma pressure_limit {F Z H R a D C M log : ℝ}
    (ineq : ∀ ε > 0, ∃ Y s t, H+Y ≤ R + a*Z + 7*C/8*D + log + t*M + ε ∧
      |Y-a*(Z-s)| ≤ C/8*D ∧ |s-F| ≤ ε/(|a|+1) ∧ t*M ≤ ε) :
    H ≤ R + a*F + C*D + log := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨Y,s,t,base,stress,err,cost⟩ := ineq (ε/3) (by positivity)
  have close : a*(s-F) ≤ ε/3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans
      ((le_div_iff₀' (by positivity)).mp err)
  linarith only [base,(abs_le.mp stress).1,close,cost]

end Orient.Vib.Pinned
