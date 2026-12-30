import LJLow.CrSmooth
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth cutoff of inverse powers and their frozen lattice sums

On the unit ball about z, all sufficiently remote terms are dilates
of one smooth compactly supported function on an annulus. The bound
for every derivative then follows from the same summable majorant.
-/

open Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

noncomputable def cutPower (s r : ℝ) (v : Plane) : ℝ :=
  Real.smoothTransition (2 * ‖v‖ / r - 1) * ‖v‖ ^ (-s)

variable {s r ℓ : ℝ}

lemma cutPower_eq (s : ℝ) (hr : 0 < r) {v : Plane} (hv : r ≤ ‖v‖) :
    cutPower s r v = ‖v‖ ^ (-s) := by
  rw [cutPower, Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith), one_mul]

lemma cutPower_zero (s r : ℝ) : cutPower s r 0 = 0 := by
  simp [cutPower, Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

theorem cutPower_smooth (s r : ℝ) : ContDiff ℝ ∞ (cutPower s r) := by
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  have hc : Continuous fun w : Plane => 2 * ‖w‖ / r - 1 := by fun_prop
  by_cases hv : v = 0
  · subst v
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds
      (show 2 * ‖(0 : Plane)‖ / r - 1 < 0 by norm_num))] with w hw
    rw [cutPower, Real.smoothTransition.zero_of_nonpos hw.le, zero_mul]
  have hd : ContDiffAt ℝ ∞ (fun w : Plane => ‖w‖) v := contDiffAt_id.norm ℝ hv
  have he : ContDiffAt ℝ ∞ (fun w : Plane => ‖w‖ ^ (-s)) v := by
    refine (((hd.log (norm_ne_zero_iff.mpr hv)).mul (contDiffAt_const (c := -s))).exp).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne_fun continuous_id (continuous_const (y := (0 : Plane))) |>.mem_nhds hv] with w hw
    exact Real.rpow_def_of_pos (norm_pos_iff.mpr hw) _
  exact (Real.smoothTransition.contDiff.contDiffAt.comp v
    (((contDiffAt_const.mul hd).div_const r).sub contDiffAt_const)).mul he

private noncomputable def annulusPower (s : ℝ) : Plane → ℝ :=
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩
  fun v => b v * cutPower s (1/2) v

private lemma annulus_smooth (s : ℝ) :
    ContDiff ℝ ∞ (annulusPower s) ∧ HasCompactSupport (annulusPower s) := by
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩
  exact ⟨b.contDiff.mul (cutPower_smooth _ _), b.hasCompactSupport.mul_right⟩

private lemma annulus_eq (s : ℝ) (v : Plane) (h : ‖v‖ ∈ Icc (1/2 : ℝ) 1) :
    annulusPower s v = ‖v‖ ^ (-s) := by
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩
  change b v * cutPower s (1/2) v = _
  rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h.2), one_mul, cutPower_eq s (by norm_num) h.1]

private lemma scaled_annulus (s : ℝ) (hr : 0 < r) {x z w : Plane}
    (hz : r + 4 < ‖z - w‖) (hx : ‖x - z‖ < 1) :
    cutPower s r (x - w) = dcy s (z - w) *
      annulusPower s ((1 + ‖z - w‖)⁻¹ • (x - w)) := by
  have hl := norm_sub_le_norm_sub_add_norm_sub z x w
  rw [norm_sub_rev z x] at hl
  have hu := norm_sub_le_norm_sub_add_norm_sub x z w
  have hc : 0 < 1 + ‖z - w‖ := by positivity
  have he : ‖(1 + ‖z - w‖)⁻¹ • (x - w)‖ = ‖x - w‖ / (1 + ‖z - w‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), div_eq_inv_mul]
  rw [cutPower_eq s hr (by linarith), annulus_eq, he, dcy, Real.div_rpow (norm_nonneg _) hc.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne']
  rw [he, mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
  constructor <;> linarith

private lemma scale_derivative {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) {C : ℝ} (hc : ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C)
    (w x : Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ‖iteratedFDeriv ℝ k (fun y => a * f (b • (y - w))) x‖ ≤ a * C := by
  have hf' : ContDiff ℝ k f := hf.of_le (by simp)
  have h : ContDiff ℝ k (fun z => f (b • z)) := hf'.comp (contDiff_id.const_smul b)
  rw [iteratedFDeriv_comp_sub (f := fun z => a * f (b • z))]
  change ‖iteratedFDeriv ℝ k (a • fun z => f (b • z)) (x - w)‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply h.contDiffAt, iteratedFDeriv_comp_const_smul b hf']
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg (pow_nonneg hb k)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ hb hb')).trans (hc _)) ha

lemma cofinite_far (hℓ : 0 < ℓ) (S : Finset Site) (z : Plane) (r : ℝ) :
    ∀ᶠ p : {p : Site // p ∉ S} in cofinite, r < ‖z - triPoint ℓ p.1‖ := by
  have h : {p : Site | ‖z - triPoint ℓ p‖ ≤ r}.Finite := by
    simpa only [mem_closedBall_zero_iff, ← sub_eq_add_neg, norm_sub_rev z] using
      Local.finite_lattice hℓ (A := Metric.closedBall 0 r) Metric.isBounded_closedBall (-z)
  have hh : ((Subtype.val : {p : Site // p ∉ S} → Site) ⁻¹' {p | ‖z - triPoint ℓ p‖ ≤ r}).Finite :=
    h.preimage Subtype.val_injective.injOn
  filter_upwards [show _ ∈ (cofinite : Filter {p : Site // p ∉ S}) from hh.compl_mem_cofinite] with p hp
  exact lt_of_not_ge hp

theorem frozen_power_smooth (hs : 2 < s) (hr : 0 < r) (hℓ : 0 < ℓ) (S : Finset Site) :
    ContDiff ℝ ∞ fun x => ∑' p : {p : Site // p ∉ S}, cutPower s r (x - triPoint ℓ p.1) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  let a := fun p : {p : Site // p ∉ S} => triPoint ℓ p.1
  let g := fun p x => if r + 4 < ‖z - a p‖ then dcy s (z - a p) *
    annulusPower s ((1 + ‖z - a p‖)⁻¹ • (x - a p)) else cutPower s r (x - a p)
  obtain ⟨hf, hb⟩ := annulus_smooth s
  choose C hC h using hb.exists_bound_iteratedFDeriv hf
  have hg : ∀ p, ContDiff ℝ ∞ (g p) := by
    intro p
    unfold g
    split_ifs
    · exact contDiff_const.mul (hf.comp ((contDiff_id.sub contDiff_const).const_smul _))
    · exact (cutPower_smooth _ _).comp (contDiff_id.sub contDiff_const)
  have hsum : ContDiff ℝ ∞ fun x => ∑' p, g p x := by
    refine contDiff_tsum_of_eventually (v := fun k p => dcy s (z - a p) * C k) hg
      (fun k _ => ((summable_dcy hℓ hs z).subtype (· ∉ S)).mul_right _) ?_
    intro k _
    filter_upwards [cofinite_far hℓ S z (r + 4)] with p hp x
    change r + 4 < ‖z - a p‖ at hp
    simp only [g, ite_eq_left hp]
    exact scale_derivative hf k (h k k le_rfl) _ _ (dcy_pos _ _).le (by positivity)
      (inv_le_one_of_one_le₀ (by simp))
  refine hsum.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z one_pos] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  refine tsum_congr fun p => ?_
  unfold g
  split_ifs with hp
  · exact scaled_annulus s hr hp hx
  · rfl

end LJ.Low
