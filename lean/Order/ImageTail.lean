import Orient.Thin.Tensor

noncomputable section
open LJ LJ.Exp
namespace Orient.Thin.Cluster

def images (w : Window) (p : Period) (x : Plane) :=
  fullSum w.m w.n p x - Gen.V w.m w.n ‖x‖

private lemma image_grad (w : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖fderiv ℝ (cutV w.m w.n) z‖ ≤ C * kd w.n z := by
  have hn : 0 < w.n := by linarith [w.hn]
  have hm := hn.trans w.hm
  have hd := sub_pos.mpr w.hm
  obtain ⟨A,hA,ha⟩ := cutPower_bound hm 1
  obtain ⟨B,hB,hb⟩ := cutPower_bound hn 1
  simp only [norm_iteratedFDeriv_one] at ha hb
  refine ⟨(w.m-w.n)⁻¹ * (w.n*A + w.m*B),by positivity,fun z => ?_⟩
  have hk : kd w.m z ≤ kd w.n z :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg z)) (neg_le_neg w.hm.le)
  have dm := (cutPower_smooth w.m).differentiable (by simp) z
  have dn := (cutPower_smooth w.n).differentiable (by simp) z
  have dd : DifferentiableAt ℝ (fun u => w.n * cutPower w.m u - w.m * cutPower w.n u) z :=
    (dm.const_mul w.n).sub (dn.const_mul w.m)
  have e : cutV w.m w.n = fun u =>
      (w.m-w.n)⁻¹ * (w.n * cutPower w.m u - w.m * cutPower w.n u) :=
    funext fun _ => div_eq_inv_mul _ _
  rw [e,fderiv_const_mul dd,fderiv_fun_sub (dm.const_mul w.n) (dn.const_mul w.m),
    fderiv_const_mul dm,fderiv_const_mul dn,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hd.le),mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn.le,Real.norm_of_nonneg hm.le,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((ha z).trans (mul_le_mul_of_nonneg_left hk hA.le)) hn.le)
    (mul_le_mul_of_nonneg_left (hb z) hm.le)

-- Each translated ball stays at least half its center's distance from the origin.
private lemma image_ball_bound (w : Window) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : Period, 4 < p.L → ∀ v : ℤ × ℤ, v ≠ 0 →
      ∀ z ∈ Metric.closedBall (p.shift v) (p.L/2),
        2 < ‖z‖ ∧ ‖Gen.V w.m w.n ‖z‖‖ ≤ D / p.L^6 * kd 6 ((growing 0).shift v) ∧
        ‖fderiv ℝ (cutV w.m w.n) z‖ ≤ D / p.L^6 * kd 6 ((growing 0).shift v) := by
  obtain ⟨A,hA,_,ha⟩ := V_bounds (by linarith [w.hn] : 2 < w.n) w.hm
  obtain ⟨B,hB,hb⟩ := image_grad w
  refine ⟨max A B * 18^6,by positivity,fun p hp v hv z hz => ?_⟩
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hz
  have hs := p.shift_lower hv
  have hhalf : ‖p.shift v‖ ≤ 2*‖z‖ := by linarith [norm_le_norm_sub_add (p.shift v) z]
  have hr : 2 < ‖z‖ := by linarith
  have he := shift_scale p (growing 0) v
  rw [show (growing 0).L = 8 by norm_num [growing]] at he
  -- L * (1 + ‖q.shift v‖) ≤ 9 * ‖p.shift v‖ ≤ 18 * ‖z‖ for q = growing 0.
  have hk : kd w.n z ≤ 18^6 / p.L^6 * kd 6 ((growing 0).shift v) := by
    have hk6 : kd w.n z ≤ kd 6 z :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg z)) (neg_le_neg w.hn)
    rw [← div_pow,← Real.rpow_ofNat]
    refine hk6.trans (kd_le_of (by norm_num) (div_pos (by norm_num) p.pos) ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ p.pos]
    linarith
  rw [mul_div_assoc,mul_assoc]
  refine ⟨hr,?_,(hb z).trans (mul_le_mul (le_max_right _ _) hk (kd_pos _ _).le (by positivity))⟩
  rw [Real.norm_eq_abs]
  exact (ha _ (by linarith : 1 ≤ ‖z‖)).2.trans
    (mul_le_mul (le_max_left _ _) hk (kd_pos _ _).le (by positivity))

theorem images_bound (w : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x : Plane, ‖x‖ ≤ p.L/2 →
      images w p x ≤ 0 ∧ |images w p x| ≤ C / p.L^6 ∧
      ∀ y : Plane, ‖y‖ ≤ p.L/2 →
        |images w p x - images w p y| ≤ C / p.L^6 * ‖x-y‖ := by
  obtain ⟨D,hD,h⟩ := image_ball_bound w
  let q := growing 0
  have hq := shift_summable (by norm_num [q,growing] : 4 < q.L) (by norm_num : (2:ℝ) < 6)
  let B := ∑' v, kd 6 (q.shift v)
  have hB : 0 < B := (kd_pos _ _).trans_le (hq.le_tsum 0 fun _ _ => (kd_pos _ _).le)
  refine ⟨D*B,by positivity,fun p hp x hx => ?_⟩
  let b := fun v => D / p.L^6 * kd 6 (q.shift v)
  have hb : Summable b := hq.mul_left _
  have hsum : ∑' v, b v = D*B / p.L^6 := by
    unfold b B
    rw [tsum_mul_left,div_mul_eq_mul_div]
  let f := fun (z : Plane) v => if v = 0 then 0 else Gen.V w.m w.n ‖z+p.shift v‖
  have ht (z : Plane) (hz : ‖z‖ ≤ p.L/2) (v : ℤ × ℤ) :
      f z v ≤ 0 ∧ ‖f z v‖ ≤ b v ∧ ∀ y : Plane, ‖y‖ ≤ p.L/2 →
        ‖f z v - f y v‖ ≤ b v * ‖z-y‖ := by
    by_cases hv : v = 0
    · have h0 : 0 ≤ b v := mul_nonneg (by positivity) (kd_pos _ _).le
      simp only [f,ite_eq_left hv,sub_self,norm_zero]
      exact ⟨le_rfl,h0,fun _ _ => mul_nonneg h0 (norm_nonneg _)⟩
    have mem (u : Plane) (hu : ‖u‖ ≤ p.L/2) :
        u+p.shift v ∈ Metric.closedBall (p.shift v) (p.L/2) := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_right] using hu
    have hv' := h p hp v hv
    obtain ⟨hr,hV,_⟩ := hv' _ (mem z hz)
    simp only [f,ite_eq_right hv]
    refine ⟨V_nonpos (by linarith [w.hn]) w.hm (by linarith),hV,fun y hy => ?_⟩
    have hdiff := (cutV_smooth w.m w.n).differentiable (by simp)
    have hLip := (convex_closedBall (p.shift v) (p.L/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hdiff u) (fun u hu => (hv' u hu).2.2) (mem y hy) (mem z hz)
    rw [add_sub_add_right_eq_sub,cutV_eq _ _ (by linarith : 1/2 ≤ ‖z+p.shift v‖),
      cutV_eq _ _ (by linarith [(hv' _ (mem y hy)).1] : 1/2 ≤ ‖y+p.shift v‖)] at hLip
    exact hLip
  have hs (z : Plane) (hz : ‖z‖ ≤ p.L/2) : Summable (f z) :=
    Summable.of_norm_bounded hb fun v => (ht z hz v).2.1
  -- Restore the central term only after proving absolute convergence of the tail.
  have he (z : Plane) (hz : ‖z‖ ≤ p.L/2) : images w p z = ∑' v, f z v := by
    rw [images,fullSum,sub_eq_iff_eq_add]
    refine (tsum_congr ?_).trans ((hs z hz).hasSum.add (hasSum_ite_eq 0 (Gen.V w.m w.n ‖z‖))).tsum_eq
    intro v
    by_cases hv : v = 0 <;> simp [f,hv]
  rw [he x hx]
  refine ⟨tsum_nonpos fun v => (ht x hx v).1,?_,fun y hy => ?_⟩
  · rw [← Real.norm_eq_abs,← hsum]
    exact (norm_tsum_le_tsum_norm (hs x hx).norm).trans
      ((hs x hx).norm.tsum_le_tsum (fun v => (ht x hx v).2.1) hb)
  rw [he y hy,← (hs x hx).tsum_sub (hs y hy),← Real.norm_eq_abs,← hsum,← tsum_mul_right]
  have hxy := ((hs x hx).sub (hs y hy)).norm
  exact (norm_tsum_le_tsum_norm hxy).trans
    (hxy.tsum_le_tsum (fun v => (ht x hx v).2.2 y hy) (hb.mul_right _))

end Orient.Thin.Cluster
