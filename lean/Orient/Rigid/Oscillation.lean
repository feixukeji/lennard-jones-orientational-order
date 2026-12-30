import Orient.Rigid.RadialMean
import Mathlib.Analysis.Complex.BorelCaratheodory

/-! Local oscillation from the modulus error. The mean value property
controls the supremum. Rotate the value at a point of nearly maximal
modulus to the positive axis and apply Borel–Carathéodory. -/
open LJ Metric Set MeasureTheory
noncomputable section
namespace Orient.Rigid

def area₁ := volume.real (ball (0:Plane) 1)

lemma area_pos : 0 < area₁ := ENNReal.toReal_pos
  (measure_ball_pos volume _ zero_lt_one).ne' (measure_ball_lt_top.ne)

lemma disc_area (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^2 * area₁ := by
  rw [Measure.addHaar_real_closedBall volume x hr]
  simp [area₁]

def errSq (F : Plane → ℂ) (x : Plane) := (‖F x‖ - 1)^2

variable {F : Plane → ℂ} {D : Set Plane} {r M : ℝ} {x : Plane}

lemma Hol.err_int (hf : Hol F D) (hs : closedBall x r ⊆ D) :
    IntegrableOn (errSq F) (closedBall x r) :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    (((hf.cont.mono hs).norm.sub continuousOn_const).pow 2)

private lemma cap (hf : Hol F D) (hs : closedBall x r ⊆ D) (hm : 0 < M)
    (h : (∫ y in closedBall x r, errSq F y) < volume.real (closedBall x r) * M^2) :
    ‖F x‖ ≤ 1+M := by
  let S := closedBall x r
  have hi : IntegrableOn F S := (hf.cont.mono hs).integrableOn_compact (isCompact_closedBall _ _)
  have ie := hf.err_int hs
  have hi' : IntegrableOn (fun _ => 2*M + M^2) S volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have b := integral_mono (hi.norm.const_mul (2*M)) (ie.add hi') (fun y => by
    change 2*M*‖F y‖ ≤ (‖F y‖-1)^2 + (2*M+M^2)
    linarith [sq_nonneg (‖F y‖-1-M)])
  rw [integral_add' ie hi',setIntegral_const,smul_eq_mul,integral_const_mul] at b
  have c := norm_integral_le_integral_norm F (μ := volume.restrict (closedBall x r))
  rw [hf.disc_mean hs,norm_smul, Real.norm_of_nonneg
    (show 0 ≤ volume.real (closedBall x r) from ENNReal.toReal_nonneg)] at c
  by_contra! hn
  have l := mul_le_mul_of_nonneg_left hn.le
    (show 0 ≤ volume.real (closedBall x r) from ENNReal.toReal_nonneg)
  unfold S at *
  linarith [mul_le_mul_of_nonneg_left (l.trans c) hm.le]

private lemma bc (hf : Hol F D) (sub : closedBall x (4*r) ⊆ D) (hr : 0 < r)
    (hm : 0 < M) (hi : ∀ y ∈ closedBall x (4*r), ‖F y‖ ≤ 1+M) (lo : 1-M ≤ ‖F x‖)
    {y : Plane} (hy : dist y x ≤ 2*r) : dist (F y) (F x) ≤ 4*M := by
  let u := Complex.exp ((F x).arg * Complex.I)
  have un : ‖u‖ = 1 := by simp [u, Complex.norm_exp]
  have ux : F x / u = (‖F x‖ : ℂ) := by
    rw [div_eq_iff (Complex.exp_ne_zero _)]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  let G (w : ℂ) := (F (x + Z.symm w) - F x) / u
  have loc (w : ℂ) (hw : w ∈ ball 0 (4*r)) : x + Z.symm w ∈ closedBall x (4*r) := by
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,LinearIsometryEquiv.norm_map]
      using (mem_ball_zero_iff.mp hw).le
  have diff : DifferentiableOn ℂ G (ball 0 (4*r)) := fun w hw =>
    (((hf.translate x w (sub (loc w hw))).sub_const _).div_const _).differentiableWithinAt
  have maps : MapsTo G (ball 0 (4*r)) {z | z.re ≤ 2*M} := by
    intro w hw
    change (G w).re ≤ _
    unfold G
    rw [sub_div,ux,Complex.sub_re,Complex.ofReal_re]
    have h := Complex.re_le_norm (F (x+Z.symm w)/u)
    rw [norm_div,un,div_one] at h
    linarith [hi _ (loc _ hw)]
  have hy' : ‖Z (y-x)‖ ≤ 2*r := by rwa [LinearIsometryEquiv.norm_map,← dist_eq_norm]
  have h := Complex.borelCaratheodory_zero (by positivity) diff maps (by positivity)
    (z := Z (y-x)) (mem_ball_zero_iff.mpr (by linarith)) (by simp [G])
  unfold G at h
  rw [LinearIsometryEquiv.symm_apply_apply,add_sub_cancel,norm_div,un,div_one,← dist_eq_norm] at h
  exact h.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))

private lemma local_bound (hf : Hol F D) (hr : 0 < r) (sub : closedBall x (6*r) ⊆ D)
    (hm : 0 < M)
    (h : (∫ y in closedBall x (6*r), errSq F y) < r^2 * area₁ * M^2) :
    ∀ y ∈ closedBall x r, dist (F x) (F y) ≤ 8*M ∧ |‖F x‖ - 1| ≤ 8*M := by
  have small (z : Plane) (hz : dist z x ≤ 5*r) :
      closedBall z r ⊆ D ∧ (∫ w in closedBall z r, errSq F w) < volume.real (closedBall z r)*M^2 := by
    have sb : closedBall z r ⊆ closedBall x (6*r) := by
      intro w hw
      exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hw,dist_triangle w z x])
    rw [disc_area _ hr.le]
    exact ⟨sb.trans sub, lt_of_le_of_lt (setIntegral_mono_set (hf.err_int sub)
      (.of_forall fun _ => sq_nonneg _) (.of_forall sb)) h⟩
  obtain ⟨p,hp,lo⟩ : ∃ p ∈ closedBall x r, 1-M ≤ ‖F p‖ := by
    by_contra! hn
    obtain ⟨s,b⟩ := small x (by rw [dist_self]; positivity)
    have hi : IntegrableOn (fun _ => M^2) (closedBall x r) volume :=
      integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
    have he := setIntegral_mono_on hi (hf.err_int s) measurableSet_closedBall (fun z hz => by
      unfold errSq
      rw [← neg_sq (‖F z‖ - 1)]
      exact pow_le_pow_left₀ hm.le (by linarith [hn z hz]) 2)
    rw [setIntegral_const, smul_eq_mul] at he
    exact b.not_ge he
  have loc (z : Plane) (hz : z ∈ closedBall p (4*r)) : dist z x ≤ 5*r := by
    linarith [mem_closedBall.mp hp,mem_closedBall.mp hz,dist_triangle z p x]
  have near : closedBall p (4*r) ⊆ D := fun z hz =>
    sub (mem_closedBall.mpr (by linarith [loc z hz]))
  have hi (z : Plane) (hz : z ∈ closedBall p (4*r)) : ‖F z‖ ≤ 1+M :=
    cap hf (small z (loc z hz)).1 hm (small z (loc z hz)).2
  have dx : dist x p ≤ 2*r := by linarith [mem_closedBall.mp hp,dist_comm p x]
  have b := bc hf near hr hm hi lo dx
  intro y hy
  have c := bc hf near hr hm hi lo (y := y) (by
    linarith [dist_triangle_right y p x,mem_closedBall.mp hp,mem_closedBall.mp hy])
  have l := abs_norm_sub_norm_le (F x) (F p)
  rw [← dist_eq_norm] at l
  have u := hi x (mem_closedBall.mpr (by linarith))
  exact ⟨by linarith [dist_triangle_right (F x) (F y) (F p)],
    abs_le.mpr ⟨by linarith [(abs_le.mp l).1],by linarith⟩⟩

lemma Hol.osc (hf : Hol F D) (hr : 0 < r) (sub : closedBall x (6*r) ⊆ D)
    {y : Plane} (hy : dist y x ≤ r) :
    r^2 * area₁ * (dist (F x) (F y))^2 ≤ 64 * ∫ z in closedBall x (6*r), errSq F z ∧
    r^2 * area₁ * (‖F x‖-1)^2 ≤ 64 * ∫ z in closedBall x (6*r), errSq F z := by
  let A := ∫ z in closedBall x (6*r), errSq F z
  have ha : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have aux (d : ℝ) (hd : 0 ≤ d)
      (h : ∀ M : ℝ, 0 < M → A < r^2 * area₁ * M^2 → d ≤ 8*M) :
      r^2 * area₁ * d^2 ≤ 64*A := by
    by_contra! hn
    have hd' : 0 < d := hd.lt_of_ne (by rintro he; rw [← he] at hn; linarith)
    have op : IsOpen {M : ℝ | A < r^2 * area₁ * M^2} :=
      isOpen_lt continuous_const (by fun_prop)
    have he : d/8 ∈ {M : ℝ | A < r^2 * area₁ * M^2} := by
      change A < _
      linarith
    obtain ⟨t,ht,hb⟩ := Metric.isOpen_iff.mp op _ he
    let m := min (t/2) (d/16)
    have mp : 0 < m := by unfold m; positivity
    have h₁ := min_le_left (t/2) (d/16)
    have h₂ := min_le_right (t/2) (d/16)
    have hm : d/8-m ∈ ball (d/8) t := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      unfold m at *
      constructor <;> linarith
    have := h (d/8-m) (by unfold m; linarith) (hb hm)
    linarith
  rw [← sq_abs (‖F x‖-1)]
  exact ⟨aux _ dist_nonneg fun _ hm h => (local_bound hf hr sub hm h y (mem_closedBall.mpr hy)).1,
    aux _ (abs_nonneg _) fun _ hm h => (local_bound hf hr sub hm h y (mem_closedBall.mpr hy)).2⟩

end Orient.Rigid
