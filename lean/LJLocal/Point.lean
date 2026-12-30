import LJLocal.PointExcess
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Stationary point processes: the law in the case of equality; Theorem 1.3 (c)
-/

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

variable {P : Measure Config}

/-! ### The period cell -/

lemma cell_eq : cell = fdom aLJ := by
  have ha := aLJ_pos
  have h3 : 0 < √3 := by positivity
  ext z
  constructor
  · rintro ⟨s, t, h1, h2, h3', h4, rfl⟩
    have e0 : (s • triPoint aLJ (1, 0) + t • triPoint aLJ (0, 1)) 0 = aLJ * (s + t / 2) := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; simp [triPoint]; ring
    have e1 : (s • triPoint aLJ (1, 0) + t • triPoint aLJ (0, 1)) 1 = √3 / 2 * aLJ * t := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; simp [triPoint]; ring
    have e2 : aLJ * (s + t / 2) - √3 / 2 * aLJ * t / √3 = aLJ * s := by field_simp; ring
    have hq : 0 < √3 / 2 * aLJ := by positivity
    simp only [fdom, mem_ofPred_eq, e0, e1, e2]
    exact ⟨⟨by positivity, by nlinarith⟩, by positivity, by nlinarith⟩
  · rintro ⟨⟨h1, h2⟩, h4, h5⟩
    refine ⟨(z 0 - z 1 / √3) / aLJ, z 1 / (√3 / 2 * aLJ), by positivity,
      (div_lt_one ha).mpr h5, by positivity, (div_lt_one (by positivity)).mpr h2, ?_⟩
    apply plane_ext
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; simp [triPoint]; field_simp; ring
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; simp [triPoint]; field_simp

lemma measurableSet_cell : MeasurableSet cell := cell_eq ▸ measurableSet_fdom aLJ

lemma sum_cell (z : Plane) : ∑' p : ℤ × ℤ, cell.indicator (1 : Plane → ℝ≥0∞) (z - ev p) = 1 := by
  rw [cell_eq, tsum_eq_single (⌊(z 0 - z 1 / √3) / aLJ⌋, ⌊z 1 / (√3 / 2 * aLJ)⌋)]
  · exact indicator_of_mem ((mem_fdom_iff aLJ_pos z _).mpr rfl) _
  · intro p hp
    exact indicator_of_notMem (fun h => hp ((mem_fdom_iff aLJ_pos z p).mp h)) _

/-- Integrals of periodic functions over translates of the cell. -/
lemma lintegral_cell_shift {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ z p, f (z + ev p) = f z) (u : Plane) :
    ∫⁻ w in cell, f (u + w) = ∫⁻ w in cell, f w := by
  set i : Plane → ℝ≥0∞ := cell.indicator 1 with hi
  have mi : Measurable i := measurable_one.indicator measurableSet_cell
  have h0 : ∀ g : Plane → ℝ≥0∞, ∫⁻ w in cell, g w = ∫⁻ w, i w * g w := by
    intro g
    rw [← lintegral_indicator measurableSet_cell]
    refine lintegral_congr fun w => ?_
    by_cases h : w ∈ cell
    · rw [indicator_of_mem h, hi, indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h, hi, indicator_of_notMem h, zero_mul]
  have m2 : ∀ p : ℤ × ℤ, Measurable fun w : Plane => i (w - ev p) := fun p =>
    mi.comp (measurable_id.sub_const _)
  have m3 : Measurable fun w : Plane => i (w - u) := mi.comp (measurable_id.sub_const _)
  rw [h0, h0]
  calc ∫⁻ w, i w * f (u + w)
      = ∫⁻ w, i (w - u) * f w := by
        rw [← lintegral_add_right_eq_self (fun w => i (w - u) * f w) u]
        refine lintegral_congr fun w => ?_
        rw [add_sub_cancel_right, add_comm w u]
    _ = ∫⁻ w, ∑' p : ℤ × ℤ, i (w - ev p) * (i (w - u) * f w) := by
        refine lintegral_congr fun w => ?_
        rw [ENNReal.tsum_mul_right, sum_cell, one_mul]
    _ = ∑' p : ℤ × ℤ, ∫⁻ w, i (w - ev p) * (i (w - u) * f w) :=
        lintegral_tsum fun p => ((m2 p).mul (m3.mul hf)).aemeasurable
    _ = ∑' p : ℤ × ℤ, ∫⁻ w, i ((w - u) - ev (-p)) * (i w * f w) := by
        refine tsum_congr fun p => ?_
        rw [← lintegral_add_right_eq_self (fun w => i (w - ev p) * (i (w - u) * f w)) (ev p)]
        refine lintegral_congr fun w => ?_
        have e : ev (-p) = -ev p := by
          have := triPoint_sub aLJ 0 p
          rw [triPoint_zero, zero_sub, zero_sub] at this
          exact this.symm
        rw [add_sub_cancel_right, hper, e, show w + ev p - u = w - u - -ev p by abel]
        ring
    _ = ∫⁻ w, ∑' p : ℤ × ℤ, i ((w - u) - ev (-p)) * (i w * f w) := by
        rw [lintegral_tsum fun p => ?_]
        exact ((mi.comp ((measurable_id.sub_const u).sub_const _)).mul (mi.mul hf)).aemeasurable
    _ = ∫⁻ w, i w * f w := by
        refine lintegral_congr fun w => ?_
        have e : ∑' p : ℤ × ℤ, i (w - u - ev (-p)) = ∑' p : ℤ × ℤ, i (w - u - ev p) :=
          (Equiv.neg (ℤ × ℤ)).tsum_eq fun p => i (w - u - ev p)
        rw [ENNReal.tsum_mul_right, e, sum_cell, one_mul]

lemma volume_cell_top : volume cell ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cell_eq ▸ volume_fdom aLJ_pos)

lemma volume_cell_pos : volume cell ≠ 0 := by
  intro h
  have h1 : (univ : Set Plane) ⊆ ⋃ p : ℤ × ℤ, (fun z => z - ev p) ⁻¹' cell := by
    intro z _
    rw [cell_eq]
    exact mem_iUnion.mpr ⟨_, (mem_fdom_iff aLJ_pos z _).mpr rfl⟩
  have h2 : (volume : Measure Plane) univ = 0 := by
    refine measure_mono_null h1 (measure_iUnion_null fun p => ?_)
    rw [(measurePreserving_sub_right volume (ev p)).measure_preimage
      measurableSet_cell.nullMeasurableSet]
    exact h
  have h3 : (volume : Measure Plane) (Metric.ball 0 1) = 0 := measure_mono_null (subset_univ _) h2
  exact volume_unit_pos h3

/-! ### Rotated lattices -/

lemma latConf_shift (θ : ℝ) (u z : Plane) :
    (latConf θ u).shift z = latConf θ (u + (rotP θ).symm z) := by
  apply Config.ext'
  change (fun x => x + z) '' (range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + u)) =
    range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + (u + (rotP θ).symm z))
  rw [← range_comp]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [← add_assoc, map_add _ _ ((rotP θ).symm z), LinearIsometryEquiv.apply_symm_apply]

lemma latConf_period (θ : ℝ) (u : Plane) (q : ℤ × ℤ) : latConf θ (u + ev q) = latConf θ u := by
  apply Config.ext'
  change (range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + (u + ev q))) =
    range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + u)
  rw [← (Equiv.addRight q).surjective.range_comp fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + u)]
  congr 1
  funext p
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [triPoint_add]
  change rotP θ (triPoint aLJ p + (u + triPoint aLJ q)) = _
  congr 1; abel

lemma rotP_add_third (θ : ℝ) (v : Plane) : rotP (θ + π / 3) v = rotP θ (rot6 v) := by
  apply plane_ext
  · rw [rotP_apply0, rotP_apply0, rot6_apply0, rot6_apply1, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · rw [rotP_apply1, rotP_apply1, rot6_apply0, rot6_apply1, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

lemma rot6_ev' (p : ℤ × ℤ) : rot6 (ev p) = ev (-p.2, p.1 + p.2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply plane_ext
  · rw [rot6_apply0, ev_apply0, ev_apply0, ev_apply1]; push_cast
    linear_combination (-aLJ * p.2 / 4) * h3
  · rw [rot6_apply1, ev_apply1, ev_apply0, ev_apply1]; push_cast; ring

lemma latConf_third (θ : ℝ) (u : Plane) : latConf (θ + π / 3) u = latConf θ (rot6 u) := by
  apply Config.ext'
  change (range fun p : ℤ × ℤ => rotP (θ + π / 3) (triPoint aLJ p + u)) =
    range fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + rot6 u)
  have hs : Function.Surjective fun p : ℤ × ℤ => (-p.2, p.1 + p.2) := fun q =>
    ⟨(q.1 + q.2, -q.1), by ext <;> simp⟩
  rw [← hs.range_comp fun p : ℤ × ℤ => rotP θ (triPoint aLJ p + rot6 u)]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [rotP_add_third, map_add]
  congr 2
  exact rot6_ev' p

lemma latConf_thirds (θ : ℝ) (k : ℤ) : ∀ u, ∃ u', latConf θ u = latConf (θ + k * (π / 3)) u' := by
  induction k using Int.induction_on with
  | zero => exact fun u => ⟨u, by simp⟩
  | succ n ih =>
    intro u
    obtain ⟨u', h⟩ := ih u
    refine ⟨rot6.symm u', ?_⟩
    rw [h]
    have e : θ + ((n : ℤ) + 1 : ℤ) * (π / 3) = θ + ((n : ℤ) : ℝ) * (π / 3) + π / 3 := by
      push_cast; ring
    rw [e, latConf_third, LinearIsometryEquiv.apply_symm_apply]
  | pred n ih =>
    intro u
    obtain ⟨u', h⟩ := ih u
    refine ⟨rot6 u', ?_⟩
    rw [h, ← latConf_third]
    congr 1
    push_cast; ring

lemma latConf_nonempty (θ : ℝ) (u : Plane) : (latConf θ u).1.Nonempty := range_nonempty _

lemma measurable_latConf : Measurable fun q : ℝ × Plane => latConf q.1 q.2 := by
  refine Config.measurable_of_meas fun B hB => ?_
  have h : ∀ q : ℝ × Plane, (latConf q.1 q.2).meas B =
      ∑' p : ℤ × ℤ, B.indicator (1 : Plane → ℝ≥0∞) (rotP q.1 (triPoint aLJ p + q.2)) := by
    intro q
    rw [← lintegral_indicator_one hB, Config.lintegral_meas]
    have hinj : Function.Injective fun p : ℤ × ℤ => rotP q.1 (triPoint aLJ p + q.2) :=
      fun p p' e => triPoint_injective aLJ_pos (add_right_cancel ((rotP q.1).injective e))
    exact ((Equiv.ofInjective _ hinj).tsum_eq
      fun x : (latConf q.1 q.2).1 => B.indicator (1 : Plane → ℝ≥0∞) x.1).symm
  simp only [h]
  refine Measurable.ennreal_tsum fun p => ?_
  refine (measurable_one.indicator hB).comp ?_
  have hrw : (fun q : ℝ × Plane => rotP q.1 (triPoint aLJ p + q.2)) = fun q : ℝ × Plane =>
      (!₂[Real.cos q.1 * (triPoint aLJ p + q.2) 0 - Real.sin q.1 * (triPoint aLJ p + q.2) 1,
        Real.sin q.1 * (triPoint aLJ p + q.2) 0 + Real.cos q.1 * (triPoint aLJ p + q.2) 1] :
          Plane) := by
    funext q
    apply plane_ext
    · rw [rotP_apply0]; simp
    · rw [rotP_apply1]; simp
  rw [hrw]
  have m : Measurable fun q : ℝ × Plane =>
      (!₂[Real.cos q.1 * (triPoint aLJ p + q.2) 0 - Real.sin q.1 * (triPoint aLJ p + q.2) 1,
        Real.sin q.1 * (triPoint aLJ p + q.2) 0 + Real.cos q.1 * (triPoint aLJ p + q.2) 1] :
          Plane) := by
    refine Continuous.measurable ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have c0 : Continuous fun q : ℝ × Plane => (triPoint aLJ p + q.2) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_const.add continuous_snd)
    have c1 : Continuous fun q : ℝ × Plane => (triPoint aLJ p + q.2) 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_const.add continuous_snd)
    have hc : Continuous fun q : ℝ × Plane => Real.cos q.1 := Real.continuous_cos.comp continuous_fst
    have hs : Continuous fun q : ℝ × Plane => Real.sin q.1 := Real.continuous_sin.comp continuous_fst
    fin_cases i
    · exact (hc.mul c0).sub (hs.mul c1)
    · exact (hs.mul c0).add (hc.mul c1)
  exact m

/-! ### The angle of a lattice -/

/-- The plane as `ℂ`. -/
def toC (v : Plane) : ℂ := ⟨v 0, v 1⟩

lemma toC_rotP (θ : ℝ) (v : Plane) : toC (rotP θ v) = Complex.exp (θ * Complex.I) * toC v := by
  apply Complex.ext
  · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact rotP_apply0 θ v
  · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    change rotP θ v 1 = Real.cos θ * v 1 + Real.sin θ * v 0
    rw [rotP_apply1]; ring

lemma measurable_toC : Measurable toC := by
  have h : toC = fun v : Plane => ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I := by
    funext v; exact Complex.mk_eq_add_mul_I _ _
  rw [h]
  refine Continuous.measurable ?_
  exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)

lemma toC_ev_pow {p : ℤ × ℤ} (hp : hexNat p = 1) : toC (ev p) ^ 6 = (aLJ : ℂ) ^ 6 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have e : toC (ev p) = (aLJ : ℂ) * ((p.1 : ℂ) + p.2 / 2 + p.2 * (((√3 : ℝ) : ℂ) / 2) * Complex.I) := by
    have h1 : toC (ev p) = ((ev p 0 : ℝ) : ℂ) + ((ev p 1 : ℝ) : ℂ) * Complex.I :=
      Complex.mk_eq_add_mul_I _ _
    rw [h1, ev_apply0, ev_apply1]; push_cast; ring
  set w := ((√3 : ℝ) : ℂ) / 2 * Complex.I with hw
  have hw2 : w ^ 2 = -3 / 4 := by rw [hw, mul_pow, div_pow, h3, hI]; norm_num
  have e' : toC (ev p) = (aLJ : ℂ) * ((p.1 : ℂ) + p.2 / 2 + p.2 * w) := by rw [e, hw]; ring
  have key : ((p.1 : ℂ) + p.2 / 2 + p.2 * w) ^ 6 = 1 := by
    have hw3 : w ^ 3 = -3 / 4 * w := by rw [pow_succ, hw2]
    have hw4 : w ^ 4 = 9 / 16 := by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2]; norm_num
    have hw5 : w ^ 5 = 9 / 16 * w := by rw [pow_succ, hw4]
    have hw6 : w ^ 6 = -27 / 64 := by rw [show w ^ 6 = (w ^ 2) ^ 3 by ring, hw2]; norm_num
    have hs := (firstShell_iff p).mp hp
    have hcases : p = (1, 0) ∨ p = (0, 1) ∨ p = (-1, 1) ∨ p = (-1, 0) ∨ p = (0, -1) ∨ p = (1, -1) := by
      revert hs; revert p
      intro p _ _ _ hs
      simp only [firstShell, Finset.mem_insert, Finset.mem_singleton] at hs
      tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;> ring_nf <;>
      (try rw [hw2]) <;> (try rw [hw3]) <;> (try rw [hw4]) <;> (try rw [hw5]) <;>
      (try rw [hw6]) <;> ring
  rw [e', mul_pow, key, mul_one]

/-- Vectors to the neighbours. -/
def nbh : Set Plane := {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1.2 * aLJ}

lemma measurableSet_nbh : MeasurableSet nbh :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- Sum of a weight over the bonds starting in the unit disc. -/
noncomputable def bondSum (w : Plane → ℝ≥0∞) (S : Config) : ℝ≥0∞ :=
  ∫⁻ x in Metric.closedBall 0 1, ∫⁻ y, nbh.indicator w (y - x) ∂S.meas ∂S.meas

lemma measurable_bondSum {w : Plane → ℝ≥0∞} (hw : Measurable w) : Measurable (bondSum w) := by
  refine Config.measurable_setLIntegral measurable_id ?_ measurableSet_closedBall
  refine Config.measurable_lintegral (α := Config × Plane) (c := Prod.fst)
    (f := fun p y => nbh.indicator w (y - p.2)) measurable_fst ?_
  exact (hw.indicator measurableSet_nbh).comp
    (measurable_snd.sub (measurable_snd.comp measurable_fst))

/-- For a lattice, the weight of a bond depends only on the angle. -/
lemma bondSum_latConf {w : Plane → ℝ≥0∞} {θ : ℝ} {c : ℝ≥0∞}
    (h : ∀ p, hexNat p = 1 → w (rotP θ (ev p)) = c) (u : Plane) :
    bondSum w (latConf θ u) = c * bondSum 1 (latConf θ u) := by
  have ha := aLJ_pos
  have key : ∀ x ∈ (latConf θ u).1, ∀ y ∈ (latConf θ u).1,
      nbh.indicator w (y - x) = c * nbh.indicator 1 (y - x) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have e : rotP θ (triPoint aLJ q + u) - rotP θ (triPoint aLJ p + u) = rotP θ (ev (q - p)) := by
      rw [← map_sub, add_sub_add_right_eq_sub, triPoint_sub]
    simp only [e]
    by_cases hv : rotP θ (ev (q - p)) ∈ nbh
    · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, mul_one]
      refine h _ ?_
      obtain ⟨h1, h2⟩ := hv
      rw [LinearIsometryEquiv.norm_map] at h1 h2
      have h3 := norm_ev_sq (q - p)
      have h4 : (0 : ℝ) < hexNat (q - p) :=
        pos_of_mul_pos_right (h3 ▸ pow_pos h1 2) (sq_nonneg _)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [h3] at h5
      have h6 : (hexNat (q - p) : ℝ) < 2 := by
        by_contra hc
        have := mul_le_mul_of_nonneg_left (not_lt.mp hc) (sq_nonneg aLJ)
        nlinarith [pow_pos ha 2]
      have a1 : 0 < hexNat (q - p) := by exact_mod_cast h4
      have a2 : hexNat (q - p) < 2 := by exact_mod_cast h6
      omega
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]
  unfold bondSum
  rw [Config.setLIntegral_ball, Config.setLIntegral_ball, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := ((Config.mem_trace _).mp hx).1
  rw [Config.lintegral_meas, Config.lintegral_meas, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => key x hx' y.1 y.2

lemma bondSum_one_pos (θ : ℝ) (u : Plane) : bondSum 1 (latConf θ u) ≠ 0 := by
  have ha := aLJ_pos
  obtain ⟨p, hp⟩ := exists_near_lattice (-u)
  set x := rotP θ (triPoint aLJ p + u) with hx
  have hxS : x ∈ (latConf θ u).1 := ⟨p, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by
    rw [hx, LinearIsometryEquiv.norm_map]
    have e : triPoint aLJ p + u = -(-u - ev p) := by rw [neg_sub, sub_neg_eq_add]
    rw [e, norm_neg]
    refine hp.trans ?_
    linarith [aLJ_bounds.2]
  have hxT : x ∈ (latConf θ u).trace 1 := (Config.mem_trace _).mpr ⟨hxS, hx1⟩
  set y := rotP θ (triPoint aLJ (p + (1, 0)) + u) with hy
  have hyS : y ∈ (latConf θ u).1 := ⟨p + (1, 0), rfl⟩
  have hyx : y - x ∈ nbh := by
    have e : y - x = rotP θ (ev (1, 0)) := by
      rw [hy, hx, ← map_sub, add_sub_add_right_eq_sub, triPoint_add, add_sub_cancel_left]
    have hn : ‖ev (1, 0)‖ = aLJ := by
      have := norm_triPoint ha.le (1, 0)
      rw [show hexNat (1, 0) = 1 by decide, Nat.cast_one, Real.sqrt_one, mul_one] at this
      exact this
    rw [e]
    refine ⟨?_, ?_⟩ <;> rw [LinearIsometryEquiv.norm_map, hn] <;> linarith
  intro h0
  unfold bondSum at h0
  rw [Config.setLIntegral_ball, Finset.sum_eq_zero_iff] at h0
  have h1 := h0 x hxT
  rw [Config.lintegral_meas, ENNReal.tsum_eq_zero] at h1
  have h2 := h1 ⟨y, hyS⟩
  rw [indicator_of_mem hyx] at h2
  exact one_ne_zero h2

lemma bondSum_one_top (S : Config) : bondSum 1 S ≠ ⊤ := by
  unfold bondSum
  rw [Config.setLIntegral_ball]
  refine ENNReal.sum_ne_top.mpr fun x _ => ?_
  have hm : MeasurableSet {y : Plane | y - x ∈ nbh} := (measurable_id.sub_const x) measurableSet_nbh
  have e : ∫⁻ y, nbh.indicator 1 (y - x) ∂S.meas = S.meas {y | y - x ∈ nbh} := by
    rw [← lintegral_indicator_one hm]; rfl
  rw [e]
  refine (S.meas_lt_top_of_bdd (r := ‖x‖ + 1.2 * aLJ) fun y hy => ?_).ne
  rw [mem_closedBall_zero_iff]
  have h1 := norm_le_norm_add_norm_sub' y x
  have h2 : ‖y - x‖ ≤ 1.2 * aLJ := hy.2
  linarith

/-- The two weights which determine the angle. -/
noncomputable def w1 (v : Plane) : ℝ≥0∞ := ENNReal.ofReal (1 + (toC v ^ 6).re / aLJ ^ 6)

noncomputable def w2 (v : Plane) : ℝ≥0∞ := ENNReal.ofReal (1 + (toC v ^ 6).im / aLJ ^ 6)

lemma measurable_w1 : Measurable w1 :=
  (((Complex.measurable_re.comp (measurable_toC.pow_const 6)).div_const _).const_add 1).ennreal_ofReal

lemma measurable_w2 : Measurable w2 :=
  (((Complex.measurable_im.comp (measurable_toC.pow_const 6)).div_const _).const_add 1).ennreal_ofReal

/-- The angle of a lattice. -/
noncomputable def angleOf (S : Config) : ℝ :=
  Complex.arg (((bondSum w1 S / bondSum 1 S).toReal - 1 : ℝ) +
    ((bondSum w2 S / bondSum 1 S).toReal - 1 : ℝ) * Complex.I) / 6

lemma measurable_angleOf : Measurable angleOf := by
  have m1 := ((measurable_bondSum measurable_w1).div (measurable_bondSum measurable_one)).ennreal_toReal
  have m2 := ((measurable_bondSum measurable_w2).div (measurable_bondSum measurable_one)).ennreal_toReal
  refine (Complex.measurable_arg.comp ?_).div_const 6
  exact (Complex.measurable_ofReal.comp (m1.sub_const 1)).add
    ((Complex.measurable_ofReal.comp (m2.sub_const 1)).mul_const _)

lemma toC_bond (θ : ℝ) {p : ℤ × ℤ} (hp : hexNat p = 1) :
    toC (rotP θ (ev p)) ^ 6 = Complex.exp ((6 * θ : ℝ) * Complex.I) * (aLJ : ℂ) ^ 6 := by
  rw [toC_rotP, mul_pow, toC_ev_pow hp, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

lemma angleOf_latConf (θ : ℝ) (u : Plane) :
    angleOf (latConf θ u) = Complex.arg (Complex.exp ((6 * θ : ℝ) * Complex.I)) / 6 := by
  have ha := aLJ_pos
  have h0 := bondSum_one_pos θ u
  have ht := bondSum_one_top (latConf θ u)
  have hre : ∀ p, hexNat p = 1 →
      w1 (rotP θ (ev p)) = ENNReal.ofReal (1 + Real.cos (6 * θ)) := by
    intro p hp
    unfold w1
    rw [toC_bond θ hp, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
      mul_div_cancel_right₀ _ (by positivity)]
  have him : ∀ p, hexNat p = 1 →
      w2 (rotP θ (ev p)) = ENNReal.ofReal (1 + Real.sin (6 * θ)) := by
    intro p hp
    unfold w2
    rw [toC_bond θ hp, ← Complex.ofReal_pow, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im,
      mul_div_cancel_right₀ _ (by positivity)]
  unfold angleOf
  rw [bondSum_latConf hre, bondSum_latConf him, ENNReal.mul_div_cancel_right h0 ht,
    ENNReal.mul_div_cancel_right h0 ht,
    ENNReal.toReal_ofReal (by linarith [Real.neg_one_le_cos (6 * θ)]),
    ENNReal.toReal_ofReal (by linarith [Real.neg_one_le_sin (6 * θ)]), add_sub_cancel_left,
    add_sub_cancel_left, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- A lattice is a translate of the lattice with angle `angleOf S`. -/
lemma latConf_angleOf (θ : ℝ) (u : Plane) :
    ∃ u', latConf θ u = latConf (angleOf (latConf θ u)) u' := by
  rw [angleOf_latConf]
  set φ := Complex.arg (Complex.exp ((6 * θ : ℝ) * Complex.I)) with hφ
  have h1 : Complex.exp (φ * Complex.I) = Complex.exp ((6 * θ : ℝ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((6 * θ : ℝ) * Complex.I))
    rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  have h2 : φ = 6 * θ + k * (2 * π) := by
    have h3 : (φ : ℂ) * Complex.I = ((6 * θ + k * (2 * π) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
  obtain ⟨u', hu'⟩ := latConf_thirds θ k u
  refine ⟨u', ?_⟩
  rw [hu']
  congr 1
  rw [h2]; ring

/-! ### The law -/

/-- The mixture formula, with a finite measure on the angles. -/
theorem law_of_lattice' (hP : Stationary P)
    (hS : ∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, S = latConf θ u) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ P.restrict {S | S.1.Nonempty} =
      (ν.prod (ProbabilityTheory.cond volume cell)).map fun q => latConf q.1 q.2 := by
  classical
  haveI := hP.prob
  have hcm := measurableSet_cell
  have hc0 := volume_cell_pos
  have hct := volume_cell_top
  have hneM : MeasurableSet {S : Config | S.1.Nonempty} := by
    have h1 : Measurable fun S : Config => S.meas univ :=
      Config.measurable_meas_set (B := fun _ => univ) measurable_id (by simp)
    have h2 : {S : Config | S.1.Nonempty} = {S | S.meas univ = 0}ᶜ := by
      ext S
      rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, S.meas_apply MeasurableSet.univ, univ_inter,
        Measure.count_eq_zero_iff, nonempty_iff_ne_empty]
    rw [h2]
    exact (h1 (measurableSet_singleton 0)).compl
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure Plane) cell) :=
    ⟨by rw [cond_apply hcm, inter_univ, ENNReal.inv_mul_cancel hc0 hct]⟩
  set ne := {S : Config | S.1.Nonempty} with hne
  haveI : IsFiniteMeasure ((P.restrict ne).map angleOf) := Measure.isFiniteMeasure_map _ _
  refine ⟨(P.restrict ne).map angleOf, inferInstance, ?_⟩
  ext A hA
  rw [Measure.map_apply measurable_latConf hA, Measure.prod_apply (measurable_latConf hA),
    lintegral_map (measurable_measure_prodMk_left (measurable_latConf hA)) measurable_angleOf,
    Measure.restrict_apply hA]
  -- the conditional probabilities
  have hcond : ∀ θ : ℝ, ProbabilityTheory.cond (volume : Measure Plane) cell
      (Prod.mk θ ⁻¹' ((fun q : ℝ × Plane => latConf q.1 q.2) ⁻¹' A)) =
      (volume cell)⁻¹ * ∫⁻ w in cell, A.indicator (1 : Config → ℝ≥0∞) (latConf θ w) := by
    intro θ
    have hB : MeasurableSet (Prod.mk θ ⁻¹' ((fun q : ℝ × Plane => latConf q.1 q.2) ⁻¹' A)) :=
      measurable_prodMk_left (measurable_latConf hA)
    rw [cond_apply hcm, inter_comm, ← Measure.restrict_apply hB, ← lintegral_indicator_one hB]
    rfl
  simp only [hcond]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc0)]
  -- the two ways of computing the double integral
  set i : Plane → ℝ≥0∞ := cell.indicator 1 with hi
  have mi : Measurable i := measurable_one.indicator hcm
  set jA : Config → ℝ≥0∞ := A.indicator 1 with hjA
  have mjA : Measurable jA := measurable_one.indicator hA
  set jn : Config → ℝ≥0∞ := ne.indicator 1 with hjn
  have mjn : Measurable jn := measurable_one.indicator hneM
  have mrot : Measurable fun q : Config × Plane => (rotP (angleOf q.1)).symm q.2 := by
    have e : ∀ q : Config × Plane, (rotP (angleOf q.1)).symm q.2 =
        !₂[Real.cos (angleOf q.1) * q.2 0 + Real.sin (angleOf q.1) * q.2 1,
          -Real.sin (angleOf q.1) * q.2 0 + Real.cos (angleOf q.1) * q.2 1] := by
      intro q
      rw [LinearIsometryEquiv.symm_apply_eq]
      have hsc := Real.sin_sq_add_cos_sq (angleOf q.1)
      apply plane_ext
      · rw [rotP_apply0]; simp; linear_combination (-(q.2 0)) * hsc
      · rw [rotP_apply1]; simp; linear_combination (-(q.2 1)) * hsc
    simp only [e]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k => ?_)
    have m0 : Measurable fun q : Config × Plane => q.2 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp measurable_snd
    have m1 : Measurable fun q : Config × Plane => q.2 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable.comp measurable_snd
    have mc : Measurable fun q : Config × Plane => Real.cos (angleOf q.1) :=
      Real.measurable_cos.comp (measurable_angleOf.comp measurable_fst)
    have ms : Measurable fun q : Config × Plane => Real.sin (angleOf q.1) :=
      Real.measurable_sin.comp (measurable_angleOf.comp measurable_fst)
    fin_cases k
    · exact (mc.mul m0).add (ms.mul m1)
    · exact (ms.neg.mul m0).add (mc.mul m1)
  set H : Config → Plane → ℝ≥0∞ := fun S z => jA S * jn S * i ((rotP (angleOf S)).symm z) with hH
  have mH : Measurable (Function.uncurry H) :=
    ((mjA.comp measurable_fst).mul (mjn.comp measurable_fst)).mul (mi.comp mrot)
  have hrotint : ∀ (θ : ℝ) (f : Plane → ℝ≥0∞), Measurable f →
      ∫⁻ z, f ((rotP θ).symm z) = ∫⁻ z, f z := fun θ f hf =>
    (rotP θ).symm.measurePreserving.lintegral_comp hf
  have hvol : ∫⁻ z, i z = volume cell := lintegral_indicator_one hcm
  -- first computation
  have I1 : ∫⁻ S, (∫⁻ z, H S z) ∂P = volume cell * P (A ∩ ne) := by
    have e1 : ∀ S, ∫⁻ z, H S z = volume cell * (A ∩ ne).indicator 1 S := by
      intro S
      simp only [hH]
      have mS : Measurable fun z : Plane => i ((rotP (angleOf S)).symm z) :=
        mi.comp (rotP (angleOf S)).symm.continuous.measurable
      rw [lintegral_const_mul _ mS, hrotint _ i mi, hvol, mul_comm]
      congr 1
      by_cases h1 : S ∈ A <;> by_cases h2 : S ∈ ne <;>
        simp [hjA, hjn, indicator, h1, h2]
    simp only [e1]
    rw [lintegral_const_mul' _ _ hct, lintegral_indicator_one (hA.inter hneM)]
  -- second computation
  have I2 : ∫⁻ S, (∫⁻ z, H S z) ∂P =
      ∫⁻ S, (jn S * ∫⁻ w in cell, jA (latConf (angleOf S) w)) ∂P := by
    rw [lintegral_lintegral_swap mH.aemeasurable]
    have e1 : ∀ z, ∫⁻ S, H S z ∂P = ∫⁻ S, H (S.shift z) z ∂P := by
      intro z
      conv_lhs => rw [← hP.shift z]
      exact lintegral_map (mH.comp measurable_prodMk_right) (Config.measurable_shift' z)
    simp only [e1]
    have mH2 : Measurable (Function.uncurry fun (z : Plane) (S : Config) => H (S.shift z) z) :=
      mH.comp ((Config.measurable_shift.comp measurable_swap).prodMk measurable_fst)
    rw [lintegral_lintegral_swap mH2.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hS] with S h
    rcases h with h | ⟨θ₀, u₀, hSl⟩
    · have h1 : S ∉ ne := by rw [hne, mem_ofPred_eq, h]; exact not_nonempty_empty
      have h2 : ∀ z, S.shift z ∉ ne := by
        intro z
        rw [hne, mem_ofPred_eq]
        rintro ⟨_, x, hx, -⟩
        rw [h] at hx; exact hx
      have h3 : jn S = 0 := indicator_of_notMem h1 _
      rw [h3, zero_mul]
      have h4 : ∀ z, H (S.shift z) z = 0 := fun z => by
        have : jn (S.shift z) = 0 := indicator_of_notMem (h2 z) _
        simp only [hH, this, mul_zero, zero_mul]
      simp only [h4, lintegral_zero]
    · obtain ⟨u₁, hu₁⟩ := latConf_angleOf θ₀ u₀
      rw [← hSl] at hu₁
      set θ₁ := angleOf S with hθ₁
      have hang : ∀ z, angleOf (S.shift z) = θ₁ := by
        intro z
        rw [hθ₁, hSl, latConf_shift, angleOf_latConf, angleOf_latConf]
      have hsh : ∀ z, S.shift z = latConf θ₁ (u₁ + (rotP θ₁).symm z) := fun z => by
        rw [← latConf_shift, ← hu₁]
      have hnS : jn S = 1 := indicator_of_mem (show S ∈ ne by
        rw [hu₁]; exact latConf_nonempty _ _) _
      have hnz : ∀ z, jn (S.shift z) = 1 := fun z => indicator_of_mem (show S.shift z ∈ ne by
        rw [hsh]; exact latConf_nonempty _ _) _
      have mF : Measurable fun w : Plane => jA (latConf θ₁ w) :=
        mjA.comp (measurable_latConf.comp measurable_prodMk_left)
      have mF2 : Measurable fun w : Plane => jA (latConf θ₁ (u₁ + w)) * i w :=
        (mF.comp (measurable_const_add u₁)).mul mi
      rw [hnS, one_mul]
      calc ∫⁻ z, H (S.shift z) z
          = ∫⁻ z, jA (latConf θ₁ (u₁ + (rotP θ₁).symm z)) * i ((rotP θ₁).symm z) := by
            refine lintegral_congr fun z => ?_
            simp only [hH]
            rw [hnz, mul_one, hang, hsh]
        _ = ∫⁻ w, jA (latConf θ₁ (u₁ + w)) * i w :=
            hrotint θ₁ (fun w => jA (latConf θ₁ (u₁ + w)) * i w) mF2
        _ = ∫⁻ w in cell, jA (latConf θ₁ (u₁ + w)) := by
            rw [← lintegral_indicator hcm]
            refine lintegral_congr fun w => ?_
            by_cases h : w ∈ cell
            · rw [indicator_of_mem h, hi, indicator_of_mem h, Pi.one_apply, mul_one]
            · rw [indicator_of_notMem h, hi, indicator_of_notMem h, mul_zero]
        _ = ∫⁻ w in cell, jA (latConf θ₁ w) :=
            lintegral_cell_shift mF (fun z p => by rw [latConf_period]) u₁
  have I3 : ∫⁻ S, (jn S * ∫⁻ w in cell, jA (latConf (angleOf S) w)) ∂P =
      ∫⁻ S in ne, (∫⁻ w in cell, jA (latConf (angleOf S) w)) ∂P := by
    rw [← lintegral_indicator hneM]
    refine lintegral_congr fun S => ?_
    by_cases h : S ∈ ne
    · rw [indicator_of_mem h, hjn, indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h, hjn, indicator_of_notMem h, zero_mul]
  rw [← I3, ← I2, I1, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- The mixture formula. -/
theorem law_of_lattice (hP : Stationary P)
    (hS : ∀ᵐ S ∂P, S.1 = ∅ ∨ ∃ θ u, S = latConf θ u) :
    ∃ ν : Measure ℝ, P.restrict {S | S.1.Nonempty} =
      (ν.prod (ProbabilityTheory.cond volume cell)).map fun q => latConf q.1 q.2 :=
  let ⟨ν, _, h⟩ := law_of_lattice' hP hS
  ⟨ν, h⟩

/-- Theorem 1.3 (c). -/
theorem stationaryGround : StationaryGround := fun _ hP h0 h1 =>
  ⟨energy_ge hP h0 h1, fun he =>
    ⟨ae_lattice hP h0 h1 he, law_of_lattice hP (ae_lattice hP h0 h1 he)⟩,
    energy_of_lattice hP h0 h1⟩

end LJ.Local
