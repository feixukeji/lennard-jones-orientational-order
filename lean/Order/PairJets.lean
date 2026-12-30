import Orient.Thin.Tensor
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Uniform decay of positive-order derivatives of the periodic pair factor. -/
noncomputable section
open Filter Topology LJ LJ.Local LJ.Exp
open scoped ContDiff Classical
namespace Orient.Thin

namespace PairJets

/- On a ball, the summable majorants justify differentiation of the series.
The final estimate uses only the sharper majorant at the point in question. -/
private lemma norm_tsum_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℤ × ℤ → Plane → F} {x : Plane} {R : ℝ}
    (hx : x ∈ Metric.ball (0 : Plane) R) (hf : ∀ v, ContDiff ℝ ∞ (f v))
    (hb : ∀ k : ℕ, ∃ B : ℤ × ℤ → ℝ, Summable B ∧
      ∀ v, ∀ z ∈ Metric.ball (0 : Plane) R, ‖iteratedFDeriv ℝ k (f v) z‖ ≤ B v)
    (j : ℕ) {g : ℤ × ℤ → ℝ} {c : ℝ} (hg : HasSum g c)
    (h : ∀ v, ‖iteratedFDeriv ℝ j (f v) x‖ ≤ g v) :
    ‖iteratedFDeriv ℝ j (fun z => ∑' v, f v z) x‖ ≤ c := by
  induction j generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    exact tsum_of_norm_bounded hg h
  | succ j ih =>
    let D := fun v => fderiv ℝ (f v)
    obtain ⟨A,hA,ha⟩ := hb 0
    obtain ⟨B,hB,hb'⟩ := hb 1
    simp only [norm_iteratedFDeriv_zero] at ha
    simp only [norm_iteratedFDeriv_one] at hb'
    have he : fderiv ℝ (fun z => ∑' v, f v z) =ᶠ[𝓝 x] fun z => ∑' v, D v z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact (hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := D) hB Metric.isOpen_ball
        (convex_ball _ _).isPreconnected
        (fun v z _ => ((hf v).differentiable (by simp) z).hasFDerivAt) hb' hx
        (Summable.of_norm_bounded hA fun v => ha v x hx) hy).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ j).eq_of_nhds]
    refine ih (f := D) (fun v => (hf v).fderiv_right (by simp)) ?_ ?_
    · intro k
      simpa only [D,norm_iteratedFDeriv_fderiv] using hb (k+1)
    · simpa only [D,norm_iteratedFDeriv_fderiv] using h

private lemma powerSum_jet {a : ℝ} (ha : 6 ≤ a) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x y : Plane,
      ‖iteratedFDeriv ℝ j (powerSum a p) (x-y)‖ ≤ C * K6 p x y := by
  obtain ⟨A,hA,h⟩ := cutPower_bound (by linarith : 0 < a) j
  obtain ⟨B,hB,h6⟩ := envelope_six
  have ha' : 2 < a := by linarith
  refine ⟨A*B,mul_pos hA (one_pos.trans_le hB),fun p hp x y => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h6 p hp x y) hA.le)
  let R := ‖x-y‖+1
  have hx : x-y ∈ Metric.ball (0 : Plane) R := by
    rw [Metric.mem_ball,dist_zero_right]; exact lt_add_one _
  refine norm_tsum_jet (f := fun v z => cutPower a (z+p.shift v)) hx
    (fun _ => (cutPower_smooth a).comp (contDiff_id.add contDiff_const))
    (fun k => shifted_bound hp ha' k (by unfold R; positivity)) j
    ((envelope_sum hp (by norm_num : (2:ℝ) < 6) (x-y)).hasSum.mul_left A) (fun v => ?_)
  rw [iteratedFDeriv_comp_add_right]
  exact (h _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (norm_nonneg _)) (neg_le_neg ha)) hA.le)

private lemma cutSum_jet (w : Window) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x y : Plane,
      ‖iteratedFDeriv ℝ j (-cutSum w.m w.n p) (x-y)‖ ≤ C * K6 p x y := by
  have hn : 2 < w.n := by linarith [w.hn]
  have hn0 : 0 < w.n := by linarith
  have hm0 := hn0.trans w.hm
  have hd := sub_pos.mpr w.hm
  obtain ⟨A,hA,ha⟩ := powerSum_jet (w.hn.trans w.hm.le) j
  obtain ⟨B,hB,hb⟩ := powerSum_jet w.hn j
  refine ⟨(w.m-w.n)⁻¹ * (w.n*A + w.m*B),by positivity,fun p hp x y => ?_⟩
  have he : cutSum w.m w.n p =
      (w.m-w.n)⁻¹ • (w.n • powerSum w.m p - w.m • powerSum w.n p) := by
    funext z
    unfold cutSum cutV powerSum
    rw [tsum_div_const, (((cut_summable hp (hn.trans w.hm) z).mul_left w.n).tsum_sub
      ((cut_summable hp hn z).mul_left w.m)),tsum_mul_left,tsum_mul_left,div_eq_inv_mul]
    rfl
  have dm : ContDiff ℝ j (powerSum w.m p) := (powerSum_smooth hp (hn.trans w.hm)).of_le (by simp)
  have dn : ContDiff ℝ j (powerSum w.n p) := (powerSum_smooth hp hn).of_le (by simp)
  have du : ContDiff ℝ j (w.n • powerSum w.m p) := dm.const_smul w.n
  have dv : ContDiff ℝ j (w.m • powerSum w.n p) := dn.const_smul w.m
  have duv : ContDiff ℝ j (w.n • powerSum w.m p - w.m • powerSum w.n p) := du.sub dv
  rw [iteratedFDeriv_neg_apply,norm_neg,he,iteratedFDeriv_const_smul_apply duv.contDiffAt,
    iteratedFDeriv_sub_apply du.contDiffAt dv.contDiffAt,iteratedFDeriv_const_smul_apply dm.contDiffAt,
    iteratedFDeriv_const_smul_apply dn.contDiffAt,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn0.le,Real.norm_of_nonneg hm0.le,
    mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha p hp x y) hn0.le)
    (mul_le_mul_of_nonneg_left (hb p hp x y) hm0.le)

private lemma common_bound (C : ℕ → ℝ) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ r, C j ≤ B := by
  obtain ⟨B,hB⟩ := ((Set.finite_Iic r).image C).bddAbove
  exact ⟨max B 1,by positivity,fun j hj => (hB ⟨j,hj,rfl⟩).trans (le_max_left _ _)⟩

private lemma smul_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → ℝ} {g : Plane → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Plane) (j : ℕ) {A B : ℝ} (hA : 0 < A)
    (ha : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun z => f z • g z) x‖ ≤ 2^j * A * B := by
  have he : ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  refine (norm_iteratedFDeriv_smul_le hf hg x (n := j) (by simp)).trans ?_
  rw [← he,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i (Finset.mem_range_succ_iff.mp hi))
    (by positivity)) (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

private def tail (w : Window) (p : Period) (z : Plane) := Real.exp (-cutSum w.m w.n p z)

private lemma tail_smooth (w : Window) {p : Period} (hp : 4 < p.L) :
    ContDiff ℝ ∞ (tail w p) :=
  (cutSum_smooth hp (by linarith [w.hn] : 2 < w.n) w.hm).neg.exp

/- At each positive order, differentiate `exp f` once first. Every Leibniz
term then contains a derivative of `f`, which supplies the spatial decay. -/
private lemma tail_jets (w : Window) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x y : Plane, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (tail w p) (x-y)‖ ≤ C ∧
      (1 ≤ j → ‖iteratedFDeriv ℝ j (tail w p) (x-y)‖ ≤ C * K6 p x y) := by
  have hn : 2 < w.n := by linarith [w.hn]
  induction r with
  | zero =>
    obtain ⟨D,_,hd⟩ := cutSum_lower hn w.hm
    refine ⟨Real.exp D,Real.exp_pos _,fun p hp x y j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    refine ⟨?_,by omega⟩
    rw [norm_iteratedFDeriv_zero,tail,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hd p hp (x-y)])
  | succ r ih =>
    obtain ⟨A,hA,ha⟩ := ih
    choose M _ hM using cutSum_jet w
    obtain ⟨B,hB,hb⟩ := common_bound M (r+1)
    let C := max A (2^r * A * B)
    have hC : 0 < C := hA.trans_le (le_max_left _ _)
    refine ⟨C,hC,fun p hp x y j hj => ?_⟩
    have hK := K6_pos p x y
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · have hf : ContDiff ℝ ∞ (-cutSum w.m w.n p) := (cutSum_smooth hp hn w.hm).neg
      have he : fderiv ℝ (tail w p) = fun z => tail w p z • fderiv ℝ (-cutSum w.m w.n p) z :=
        funext fun z => fderiv_exp (hf.differentiable (by simp) z)
      have h : ‖iteratedFDeriv ℝ (r+1) (tail w p) (x-y)‖ ≤ C * K6 p x y := by
        rw [← norm_iteratedFDeriv_fderiv,he]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le)
        rw [mul_assoc (2^r * A)]
        refine smul_jet (tail_smooth w hp) (hf.fderiv_right (by simp)) _ _ hA
          (fun i hi => (ha p hp x y i hi).1) (fun i hi => ?_)
        rw [norm_iteratedFDeriv_fderiv]
        exact (hM (i+1) p hp x y).trans
          (mul_le_mul_of_nonneg_right (hb _ (Nat.succ_le_succ hi)) hK.le)
      exact ⟨h.trans (mul_le_of_le_one_right hC.le (K6_le_one _ _ _)),fun _ => h⟩
    · obtain ⟨h,h'⟩ := ha p hp x y j (Nat.le_of_lt_succ hj)
      exact ⟨h.trans (le_max_left _ _),fun hj' => (h' hj').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le)⟩

private def core (w : Window) (z : Plane) :=
  boltzmann w.m w.n 1 z * Real.exp (cutV w.m w.n z)

private lemma core_smooth (w : Window) : ContDiff ℝ ∞ (core w) :=
  (boltzmann_smooth w.hn w.hm one_pos).mul (cutV_smooth w.m w.n).exp

/- The near representation uses the smooth extension of the Boltzmann
factor at zero, so it holds at a lattice coincidence as well. -/
private lemma pair_local (w : Window) {p : Period} (hp : 4 < p.L) (x : Plane) :
    (pair w.m w.n 1 p =ᶠ[𝓝 x] tail w p) ∨ ∃ v, ‖x+p.shift v‖ < 2 ∧
      pair w.m w.n 1 p =ᶠ[𝓝 x] fun z => core w (z+p.shift v) • tail w p z := by
  have hn : 2 < w.n := by linarith [w.hn]
  by_cases h : ∃ v, ‖x+p.shift v‖ < 2
  · obtain ⟨v,hv⟩ := h
    have he : ∀ᶠ z in 𝓝 x, ‖z + p.shift v‖ < 2 :=
      (continuous_id.add_const (p.shift v)).norm.continuousAt (gt_mem_nhds hv)
    refine Or.inr ⟨v,hv,?_⟩
    filter_upwards [he] with z hz
    rw [pair_near hp hn w.hm 1 hz,core,smul_eq_mul,mul_assoc,tail,← Real.exp_add]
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
    have hh := hfar v
    rw [hv,norm_zero] at hh
    norm_num at hh
  have he : fullSum w.m w.n p y = cutSum w.m w.n p y :=
    tsum_congr fun v => (cutV_eq w.m w.n (hfar v).le).symm
  rw [pair,ite_eq_right h0,he,neg_one_mul,tail]

end PairJets

open PairJets in
theorem unit_pair_jets (w : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x y : Plane, ∀ j : ℕ, 1 ≤ j → j ≤ 7 →
    ‖iteratedFDeriv ℝ j (pair w.m w.n 1 p) (x-y)‖ ≤ C * K6 p x y := by
  obtain ⟨A,hA,ha⟩ := tail_jets w 7
  have hc := core_smooth w
  choose M hM using fun i : ℕ => (isCompact_closedBall (0 : Plane) 2).exists_bound_of_continuousOn
    (hc.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  obtain ⟨B,hB,hb⟩ := common_bound M 7
  refine ⟨max A (2^7 * B * A * 3^6),by positivity,fun p hp x y j hj hj' => ?_⟩
  have hK := K6_pos p x y
  rcases pair_local w hp (x-y) with he|⟨v,hv,he⟩
  · rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact ((ha p hp x y j hj').2 hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le)
  have hk : 1 ≤ 3^6 * K6 p x y := by
    have hd := d_nonneg p x y
    rw [K6,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [d_le p x y v]) _
  have hcv : ContDiff ℝ ∞ (fun z => core w (z+p.shift v)) :=
    hc.comp (contDiff_id.add contDiff_const)
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le)
  rw [mul_assoc (2^7 * B * A)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hk)
  refine (smul_jet hcv (tail_smooth w hp) (x-y) j hB ?_
    (fun i hi => (ha p hp x y i (hi.trans hj')).1)).trans ?_
  · intro i hi
    rw [iteratedFDeriv_comp_add_right]
    exact (hM i _ (mem_closedBall_zero_iff.mpr hv.le)).trans (hb i (hi.trans hj'))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj') hB.le) hA.le

end Orient.Thin
