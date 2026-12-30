import SunHu.Droplet
import SunHu.Change

/-! Finiteness of the planar integral in §9.3 for all real m>n≥6.
The diagonal is harmless with Lean's convention for negative powers. -/
open LJ LJ.Low MeasureTheory Metric Set Filter Topology Real
noncomputable section
namespace SunHu.Powers
variable (p : Powers)

def radial (β s : ℝ) (x : Plane) := ‖x‖^(-s)*exp (-β*p.potential ‖x‖)

theorem repulsion :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < η →
      p.n/(2*(p.m-p.n))*t^(-p.m) ≤ p.potential t := by
  have a := p.m_pos
  have b := p.n_pos
  have d := p.gap
  have c := (continuous_rpow_const d.le).continuousAt (x:=(0:ℝ))
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp c (p.n/(2*p.m)) (by positivity)
  refine ⟨min 1 δ,lt_min one_pos hδ,min_le_left _ _,?_⟩
  intro t ht e
  have f := h (x:=t) (by simpa [Real.dist_eq,abs_of_pos ht] using (lt_min_iff.mp e).2)
  rw [Real.dist_eq,zero_rpow d.ne',sub_zero,abs_of_pos (rpow_pos_of_pos ht _)] at f
  have l := mul_le_mul_of_nonneg_left ((lt_div_iff₀ (by positivity)).mp f).le
    (rpow_pos_of_pos ht (-p.m)).le
  have u : t^(-p.m)*t^(p.m-p.n) = t^(-p.n) := by rw [←rpow_add ht];ring_nf
  unfold potential Gen.V
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) d]
  have k : 2*p.m*t^(-p.n) ≤ p.n*t^(-p.m) := by
    rw [←u]
    linarith
  linarith [mul_le_mul_of_nonneg_left k d.le]

theorem radial_meas (β s : ℝ) : Measurable (p.radial β s) := by
  unfold radial potential Gen.V
  fun_prop

theorem radial_int {β s : ℝ} (hb : 0 < β) (hs : p.n ≤ s) (sm : s ≤ p.m) :
    Integrable (p.radial β s) := by
  have hp := p.n_pos
  have hg := p.gap
  have sp := hp.trans_le hs
  obtain ⟨η,hη,small,a⟩ := p.repulsion
  obtain ⟨D,hD,tail⟩ := GB.V_ge p.n_gt p.hm
  obtain ⟨C,hC,major⟩ := pow_le_dcy hη hp.le hs
  let V := ball (0:Plane) η
  let c := β*(p.n/(2*(p.m-p.n)))
  have pc : 0 < c := by unfold c; positivity
  have nn (x : Plane) : 0 ≤ p.radial β s x := by unfold radial; positivity
  rw [←integrableOn_univ,←union_compl_self V,integrableOn_union]
  constructor
  · have i : IntegrableOn (fun _ : Plane => 1/c) V := integrableOn_const measure_ball_lt_top.ne
    apply i.mono' (p.radial_meas β s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_ball (x:=(0:Plane)) (ε:=η))] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    have y : ‖x‖ < η := mem_ball_zero_iff.mp hx
    by_cases z : ‖x‖ = 0
    · rw [radial,z,zero_rpow (neg_ne_zero.mpr sp.ne'),zero_mul]
      positivity
    have r := lt_of_le_of_ne (norm_nonneg x) (Ne.symm z)
    have f : c*‖x‖^(-s) ≤ exp (β*p.potential ‖x‖) := by
      apply (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_ge r (y.le.trans small) (neg_le_neg sm)) pc.le).trans
      apply le_trans _ (Real.add_one_le_exp _)
      unfold c
      linarith [mul_le_mul_of_nonneg_left (a _ r y) hb.le]
    rw [radial,neg_mul,exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) pc,
      one_mul,mul_comm]
    exact f
  · have i : Integrable (dcy p.n) := integrable_one_add_norm (by simpa [Plane] using p.n_gt)
    apply ((i.const_mul C).mul_const (exp (β*D))).integrableOn.mono'
      (p.radial_meas β s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_ball (x:=(0:Plane)) (ε:=η)).compl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    have y : η ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hx)
    have t := major x y
    apply mul_le_mul t (exp_le_exp.mpr ?_) (exp_pos _).le
      ((rpow_nonneg (norm_nonneg x) _).trans t)
    unfold potential
    have b : -D ≤ Gen.V p.m p.n ‖x‖ :=
      (neg_le_neg (mul_le_of_le_one_right hD.le (dcy_le_one hp.le x))).trans (tail x)
    linarith [mul_le_mul_of_nonneg_left b hb.le]

end SunHu.Powers

