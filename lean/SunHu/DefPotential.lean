import SunHu.DefFund

/-! The minorant used in §4.1. All constants needed by the uncovered
area comparison refer to the Euclidean minorant, independent of the
period. The finite period kernel itself may have a larger sup norm. -/
open LJ LJ.Low Real MeasureTheory
open scoped ENNReal Classical FourierTransform
noncomputable section
namespace SunHu.Defect.Kernel

def unitArea := √3/2
theorem unit_pos : 0 < unitArea := by unfold unitArea; positivity

def area (M : ℝ) := ENNReal.ofReal unitArea⁻¹ • volume.restrict (cell0 M)

theorem measure_le {M : ℝ} (mp : 0 < M) :
    area M Set.univ ≤ ENNReal.ofReal (M^2) := by
  rw [area,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  apply (mul_le_mul_right (LJ.Low.Index.cell_area mp) _).trans
  have p := unit_pos
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr p.le)]
  change ENNReal.ofReal (unitArea⁻¹*(unitArea*M^2)) ≤ _
  rw [inv_mul_cancel_left₀ p.ne']

theorem area_le {M : ℝ} (mp : 0 < M) : (area M).real Set.univ ≤ M^2 :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (measure_le mp)).trans
    (ENNReal.toReal_ofReal (sq_nonneg M)).le

theorem area_finite {M : ℝ} (mp : 0 < M) : IsFiniteMeasure (area M) :=
  ⟨(measure_le mp).trans_lt ENNReal.ofReal_lt_top⟩

structure Minor (p : Powers) where
  H : Plane → ℝ
  regular : IsPosDefRadial H
  lower : ∀ x, x ≠ 0 → H x ≤ ‖x‖^(-p.m)
  C : ℝ
  pos : 0 < C
  decay : ∀ x, |H x| ≤ C*dcy p.m x
  value : H 0 = p.k₀-Gen.Z p.m
  total : (∫ y, H y) = unitArea*p.k₀

variable {p : Powers} {M : ℝ}

theorem k_pos (p : Powers) : 0 < p.k₀ :=
  mul_pos (half_pos p.m_pos) (Gen.Zm_pos p.n_gt p.hm)

namespace Minor
variable (u : Minor p)

def K (M : ℝ) := periodized u.H (triHom M)
def rowPrice := 1+unitArea⁻¹*(∫ z, |u.H z|)

theorem rowPrice_pos : 0 < u.rowPrice := by
  have a := unit_pos
  have h : 0 ≤ ∫ z, |u.H z| := integral_nonneg (fun _ => abs_nonneg _)
  unfold rowPrice
  positivity

theorem summable (mp : 0 < M) (z : Plane) :
    Summable fun d => u.H (z+triHom M d) := by
  apply Summable.of_norm_bounded ((summable_dcy mp (p.n_gt.trans p.hm) (-z)).mul_left u.C)
  intro d
  rw [Real.norm_eq_abs,show -z-triPoint M d = -(z+triPoint M d) by abel,dcy_neg]
  exact u.decay _

theorem psd (mp : 0 < M) : PSD (u.K M) :=
  period_psd (radial_psd u.regular) (u.summable mp)

theorem symmetric (M : ℝ) : ∀ x y, u.K M x y = u.K M y x :=
  period_symm (fun x => u.regular.radial _ _ (norm_neg x)) _

theorem bounded (mp : 0 < M) : ∃ K : ℝ, ∀ x y, |u.K M x y| ≤ K := by
  let f := fun d : Index => u.C*((1+M)^p.m*dcy p.m (triHom M d))
  have sm : Summable f :=
    ((summable_dcy_zero mp (p.n_gt.trans p.hm)).mul_left _).mul_left _
  refine ⟨∑' d, f d,?_⟩
  intro x y
  obtain ⟨k,t,_⟩ := cell0_unique mp (x-y)
  have e := cell0_norm mp t
  unfold K periodized
  rw [←(Equiv.subRight k).tsum_eq,←Real.norm_eq_abs]
  have b (d : Index) : ‖u.H (x-y+triHom M (Equiv.subRight k d))‖ ≤ f d := by
    rw [Real.norm_eq_abs,Equiv.subRight_apply,map_sub,show
      x-y+(triHom M d-triHom M k) = (x-y-triHom M k) - -triHom M d by abel]
    apply (u.decay _).trans
    apply mul_le_mul_of_nonneg_left _ u.pos.le
    apply (dcy_shift p.m_pos.le _ _).trans
    rw [dcy_neg]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
      (add_le_add_right e _) p.m_pos.le) (dcy_pos _ _).le
  have m := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b sm
  exact (norm_tsum_le_tsum_norm m).trans (m.tsum_le_tsum b sm)


theorem rows (mp : 0 < M) (ν : Measure Plane) [IsFiniteMeasure ν] :
    Rows ν (u.K M) := by
  obtain ⟨C,k⟩ := u.bounded mp
  apply Rows.of_bound (u.symmetric _) _ k
  exact Measurable.tsum fun d =>
    u.regular.continuous.measurable.comp
      ((measurable_fst.sub measurable_snd).add_const (triHom M d))

theorem row_A (mp : 0 < M) (x : Plane) : ∫ y, u.K M x y ∂area M = p.k₀ := by
  rw [area,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr unit_pos.le),K,
    row_mass mp u.regular.integrable,u.total,inv_mul_cancel_left₀ unit_pos.ne']

theorem row_abs (mp : 0 < M) (x : Plane) : ∫ y, |u.K M x y| ∂area M ≤ u.rowPrice := by
  have h := u.regular.integrable.abs
  have e := row_mass mp h x
  have i : Integrable (periodized (fun z => |u.H z|) (triHom M) x)
      (volume.restrict (cell0 M)) := by
    have t : 0 < (∫ z, |u.H z|) := by
      apply lt_of_lt_of_le _ (integral_mono u.regular.integrable h (fun z => le_abs_self _))
      rw [u.total]
      exact mul_pos unit_pos (k_pos p)
    exact Integrable.of_integral_ne_zero (ne_of_eq_of_ne e t.ne')
  have b (y : Plane) : |u.K M x y| ≤ periodized (fun z => |u.H z|) (triHom M) x y :=
    norm_tsum_le_tsum_norm (u.summable mp (x-y)).norm
  have a := integral_mono_of_nonneg (μ:=volume.restrict (cell0 M))
    (ae_of_all _ (fun y => abs_nonneg (u.K M x y))) i (ae_of_all _ b)
  rw [area,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal
    (inv_nonneg.mpr unit_pos.le)]
  exact (mul_le_mul_of_nonneg_left (a.trans e.le)
    (inv_nonneg.mpr unit_pos.le)).trans (le_add_of_nonneg_left zero_le_one)

theorem deficit {ι : Type} [Fintype ι] (mp : 0 < M)
    {x : ι → Plane} {A : Set Plane} (m : MeasurableSet A)
    (gap : ∀ y ∈ A, field (u.K M) x (fun _ => 1) y ≤ p.k₀/2) :
    p.k₀^2/(4*u.rowPrice)*(area M).real A ≤
      discrepancy (u.K M) x p.k₀ (M^2) := by
  let := area_finite mp
  apply ((u.psd mp).hole (u.rows mp _) x (k_pos p) u.rowPrice_pos (u.row_A mp)
    (u.row_abs mp) m (u.rows mp _) gap).trans
  unfold discrepancy
  exact add_le_add_right (mul_le_mul_of_nonneg_left (area_le mp) (k_pos p).le) _

end Minor
end SunHu.Defect.Kernel
