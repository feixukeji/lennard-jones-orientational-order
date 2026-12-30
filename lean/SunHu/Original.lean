import SunHu.TorusDensity

/-! The original unrestricted grand canonical gas on a triangular
torus. Particle count is random and no hard core is imposed. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Topology Real Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

variable (p : Powers) {R : ℝ} (h : 0 < R) (β μ : ℝ)

def raw : Measure Config :=
  Measure.sum (fun k : ℕ => (k.factorial:ℝ≥0∞)⁻¹ •
    (((volume.restrict (Unordered.region (cell0 R) k)).withDensity
      (fun x => density p R β μ x)).map (fun x => lift h x)))

def partition :=
  Unordered.base (cell0 R) blank (weight p R β μ (rhombus h).W)

def gas := (partition p h β μ)⁻¹ • raw p h β μ

theorem raw_integral {f : Config → ℝ≥0∞} (m : Measurable f) :
    ∫⁻ X, f X ∂raw p h β μ =
      mass (rhombus h).W (fun _ x => density p R β μ x * f (lift h x)) := by
  rw [raw,lintegral_sum_measure]
  apply tsum_congr
  intro k
  have ml := lift_meas h k
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map m ml]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul _ (density_meas p h β μ k)
    (show Measurable (fun x => f (lift h x)) from m.comp ml)

theorem raw_restrict {f : Config → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ X, f (X.inn (cell0 R)) ∂raw p h β μ) =
      Unordered.base (cell0 R) blank (fun X => weight p R β μ (rhombus h).W X * f X) := by
  have t : Measurable (fun X : Config => f (X.inn (cell0 R))) :=
    m.comp (Config.measurable_inn (measurableSet_cell0 R))
  rw [raw_integral p h β μ t]
  apply mass_congr (g:=fun _ x => weight p R β μ (rhombus h).W (blank.add x)*f (blank.add x))
  intro k x hi u
  rw [density_weight p h β μ hi u,lift_inner h u]

theorem partition_eq : raw p h β μ Set.univ = partition p h β μ := by
  have e := raw_restrict p h β μ (f:=fun _ => 1) measurable_const
  simpa only [lintegral_one,mul_one,partition] using e

theorem partition_bounds (hb : 0 < β) :
    0 < partition p h β μ ∧ partition p h β μ ≠ ⊤ := by
  obtain ⟨a,b⟩ := Z_bounds p (rhombus h) hb μ
  exact ⟨zero_lt_one.trans_le a,b⟩

theorem in_cell (hb : 0 < β) : InCell p β μ (rhombus h) (gas p h β μ) := by
  obtain ⟨a,b⟩ := partition_bounds p h β μ hb
  refine ⟨_,a,b,?_⟩
  intro f mf
  rw [gas,lintegral_smul_measure,smul_eq_mul]
  exact congrArg (fun t => (partition p h β μ)⁻¹ * t) (raw_restrict p h β μ mf)

theorem stationary (hb : 0 < β) : Stationary (gas p h β μ) := by
  obtain ⟨a,b⟩ := partition_bounds p h β μ hb
  constructor
  · constructor
    rw [gas,Measure.smul_apply,smul_eq_mul,partition_eq,
      ENNReal.inv_mul_cancel a.ne' b]
  · intro z
    ext A m
    let f := A.indicator (1:Config → ℝ≥0∞)
    have mf : Measurable f := measurable_one.indicator m
    have t : Measurable fun X => f (Config.shift z X) :=
      mf.comp (Config.measurable_shift' _)
    rw [←lintegral_indicator_one m,←lintegral_indicator_one m,
      lintegral_map mf (Config.measurable_shift' _),gas,lintegral_smul_measure,
      lintegral_smul_measure,smul_eq_mul,smul_eq_mul,raw_integral p h β μ t,
      raw_integral p h β μ mf]
    congr 1
    apply tsum_congr
    intro k
    exact congrArg (fun u => (k.factorial:ℝ≥0∞)⁻¹*u)
      (density_translate p h β μ f k z)

end SunHu.Period

