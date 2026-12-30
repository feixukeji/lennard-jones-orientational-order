import Orient.Thin.PairDecay

noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ContDiff
namespace Orient.Thin
variable {p : Period} {m n : ℝ}

private def core (m n : ℝ) (x : Plane) :=
  boltzmann m n 1 x * Real.exp (cutV m n x)

private lemma core_smooth (hn : 6 ≤ n) (hm : n < m) :
    ContDiff ℝ ∞ (core m n) := (boltzmann_smooth hn hm one_pos).mul (cutV_smooth m n).exp

private lemma pair_local (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (x : Plane) :
    let g := fun z => Real.exp (-cutSum m n p z)
    (pair m n 1 p =ᶠ[𝓝 x] g) ∨ ∃ v, ‖x+p.shift v‖ < 2 ∧
      pair m n 1 p =ᶠ[𝓝 x] fun z => core m n (z+p.shift v) * g z := by
  intro g
  by_cases h : ∃ v, ‖x+p.shift v‖ < 2
  · obtain ⟨v,hv⟩ := h
    have he : ∀ᶠ z in 𝓝 x, ‖z + p.shift v‖ < 2 :=
      (continuous_id.add_const (p.shift v)).norm.continuousAt (gt_mem_nhds hv)
    refine Or.inr ⟨v,hv,?_⟩
    filter_upwards [he] with z hz
    rw [pair_near hp hn hm 1 hz,core,mul_assoc]
    unfold g
    rw [← Real.exp_add]
    congr 2; ring
  left
  push Not at h
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hy
  have hfar (v) : 1/2 < ‖y+p.shift v‖ := by
    have hh := norm_le_norm_sub_add (x+p.shift v) (y+p.shift v)
    rw [add_sub_add_right_eq_sub] at hh
    linarith [h v]
  have h0 : ¬∃ v, y+p.shift v = 0 := by
    rintro ⟨v,hv⟩
    have h3 := hfar v; rw [hv,norm_zero] at h3; norm_num at h3
  have he : fullSum m n p y = cutSum m n p y :=
    tsum_congr fun v => (cutV_eq m n (hfar v).le).symm
  rw [pair,ite_eq_right h0,he,neg_one_mul]

theorem pair_grad (hn : 6 ≤ n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x,
      ‖fderiv ℝ (pair m n 1 p) x‖ ≤ C * envelope n p x := by
  have hn' : 2 < n := by linarith
  have hd := core_smooth hn hm
  have hc := isCompact_closedBall (0 : Plane) 2
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C,hC,hg⟩ := cutSum_grad hn' hm
  obtain ⟨D,hD,hl⟩ := cutSum_lower hn' hm
  refine ⟨(1+|A|)*Real.exp D*C+Real.exp D*|B| * 3^n,by positivity,fun p hp x => ?_⟩
  let g := fun z => Real.exp (-cutSum m n p z)
  have hcs := (cutSum_smooth hp hn' hm).differentiable (by simp) x
  have hgn : ‖g x‖ ≤ Real.exp D := by
    unfold g; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hl p hp x])
  have hgd : DifferentiableAt ℝ g x := hcs.neg.exp
  have hg' : ‖fderiv ℝ g x‖ ≤ Real.exp D * (C * envelope n p x) := by
    have hneg : DifferentiableAt ℝ (fun z => -cutSum m n p z) x := hcs.neg
    unfold g
    rw [fderiv_exp hneg,fderiv_fun_neg,norm_smul,norm_neg]
    exact mul_le_mul hgn (hg _ hp _) (norm_nonneg _) (Real.exp_pos _).le
  have hpos := envelope_nonneg n p x
  rw [add_mul]
  rcases pair_local hp hn' hm x with he|⟨v,hv,he⟩
  · rw [he.fderiv_eq]
    refine hg'.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_assoc,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg _))
  have h3 : 1 ≤ (3:ℝ)^n * envelope n p x := by
    have h4 : (3:ℝ)^(-n) ≤ kd n (x+p.shift v) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)] at h4
    rw [← inv_mul_le_iff₀ (by positivity : 0 < (3:ℝ)^n),mul_one]
    exact h4.trans ((envelope_sum hp hn' _).le_tsum v fun _ _ => (kd_pos _ _).le)
  have hcd : DifferentiableAt ℝ (fun z => core m n (z+p.shift v)) x :=
    (hd.differentiable (by simp) _).comp x (differentiableAt_id.add_const _)
  have hmem := mem_closedBall_zero_iff.mpr hv.le
  rw [he.fderiv_eq,fderiv_fun_mul hcd hgd,fderiv_comp_add_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,mul_assoc,mul_assoc]
    exact mul_le_mul ((hA _ hmem).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
      hg' (norm_nonneg _) (by positivity)
  · rw [norm_smul,mul_assoc (Real.exp D * |B|)]
    exact (mul_le_mul hgn ((hB _ hmem).trans (le_abs_self _)) (norm_nonneg _)
      (Real.exp_pos _).le).trans (le_mul_of_one_le_right (by positivity) h3)

lemma pair_off (m n β : ℝ) {x y : Plane} (hy : y ∈ p.domain) (h : p.fold x ≠ y) :
    pair m n β p (x-y) = Real.exp (-β * fullSum m n p (x-y)) := by
  refine ite_eq_right ?_
  rintro ⟨v,hv⟩
  have e : x+p.shift v = y := by
    rw [← sub_eq_zero,show x+p.shift v-y=x-y+p.shift v by abel,hv]
  exact h ((p.fold_add x v).symm.trans ((congrArg p.fold e).trans (p.fold_id hy)))

lemma fullSum_fold (p : Period) (m n : ℝ) (x y : Plane) :
    fullSum m n p (p.fold x-y) = fullSum m n p (x-y) := by
  rw [← fullSum_shift p m n (p.fold x-y) (p.index x),
    show p.fold x-y+p.shift (p.index x) = x-y by unfold Period.fold; abel]

lemma envelope_fold (p : Period) (n : ℝ) (x y : Plane) :
    envelope n p (p.fold x-y) = envelope n p (x-y) := by
  unfold envelope
  conv_rhs => rw [← (Equiv.subRight (p.index x)).tsum_eq]
  refine tsum_congr fun v => ?_
  change _ = kd n (x-y+p.shift (v-p.index x))
  rw [p.shift_sub,Period.fold]
  congr 1; abel

end Orient.Thin
