import LJLow.CrPower

/-!
# A smooth Hamiltonian for the score

Regularise below ℓ/4. For a configuration in the container every mobile
particle has distance at least ℓ/2 from every frozen site. Only mobile
pairs contribute to the difference between the two energies.
-/

open Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

variable {m n ℓ : ℝ} {S : Finset Site} {N : ℕ} {x : Fin N → Plane}

noncomputable def softPair (m n ℓ : ℝ) (v : Plane) : ℝ :=
  (n * cutPower m (ℓ / 4) v - m * cutPower n (ℓ / 4) v) / (m - n)

noncomputable def softOuter (m n ℓ : ℝ) (S : Finset Site) (v : Plane) : ℝ :=
  (n * (∑' p : {p : Site // p ∉ S}, cutPower m (ℓ / 4) (v - triPoint ℓ p.1)) -
   m * (∑' p : {p : Site // p ∉ S}, cutPower n (ℓ / 4) (v - triPoint ℓ p.1))) / (m - n)

noncomputable def softEnergy (m n ℓ : ℝ) (S : Finset Site) (x : Fin N → Plane) : ℝ :=
  1/2 * ∑ i, ∑ j, softPair m n ℓ (x i - x j) + ∑ i, softOuter m n ℓ S (x i)

noncomputable def coreEnergy (m n ℓ : ℝ) (x : Fin N → Plane) : ℝ :=
  1/2 * ∑ i, ∑ j, (pot m n (x i - x j) - softPair m n ℓ (x i - x j))

theorem softPair_smooth (m n ℓ : ℝ) : ContDiff ℝ ∞ (softPair m n ℓ) :=
  ((contDiff_const.mul (cutPower_smooth _ _)).sub
    (contDiff_const.mul (cutPower_smooth _ _))).div_const _

theorem softEnergy_smooth (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (S : Finset Site) (N : ℕ) :
    ContDiff ℝ ∞ (softEnergy m n ℓ S (N := N)) := by
  have ho : ContDiff ℝ ∞ (softOuter m n ℓ S) :=
    ((contDiff_const.mul (frozen_power_smooth (hn.trans hm) (show 0 < ℓ/4 by positivity) hℓ S)).sub
      (contDiff_const.mul (frozen_power_smooth hn (show 0 < ℓ/4 by positivity) hℓ S))).div_const _
  have h := softPair_smooth m n ℓ
  unfold softEnergy
  exact (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    h.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Fin N → Plane => x i - x j)))).add
    (ContDiff.sum fun i _ => ho.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Fin N → Plane => x i)))

lemma softPair_eq (m n : ℝ) (hℓ : 0 < ℓ) {v : Plane} (hv : ℓ / 4 ≤ ‖v‖) :
    softPair m n ℓ v = pot m n v := by
  unfold softPair
  rw [cutPower_eq m (by positivity) hv, cutPower_eq n (by positivity) hv]
  rfl

lemma frozen_gap (hℓ : 0 < ℓ) {z : Plane} (hz : z ∈ voronoiUnion ℓ S)
    {p : Site} (hp : p ∉ S) : ℓ / 2 ≤ ‖z - triPoint ℓ p‖ := by
  obtain ⟨q, hq, he⟩ := (mem_voronoiUnion S).mp hz
  have h1 := norm_triPoint_pos hℓ (sub_ne_zero.mpr (show p ≠ q from fun e => hp (e.symm ▸ hq)))
  rw [triPoint_sub'] at h1
  have h2 := norm_sub_le (z - triPoint ℓ q) (z - triPoint ℓ p)
  rw [sub_sub_sub_cancel_left] at h2
  linarith [he p]

lemma softOuter_eq (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {z : Plane}
    (hz : ∀ p ∉ S, ℓ / 4 ≤ ‖z - triPoint ℓ p‖) :
    softOuter m n ℓ S z = ∑' p : {p : Site // p ∉ S}, pot m n (z - triPoint ℓ p.1) := by
  let v := fun p : {p : Site // p ∉ S} => z - triPoint ℓ p.1
  have hs : ∀ s : ℝ, 2 < s → Summable fun p => cutPower s (ℓ / 4) (v p) := by
    intro s h
    have ht : Summable fun p => dcy s (v p) := (summable_dcy hℓ h z).subtype _
    refine Summable.of_norm_bounded_eventually (ht.mul_left ((2 : ℝ) ^ s)) ?_
    filter_upwards [cofinite_far hℓ S z 1] with p hp
    change 1 < ‖v p‖ at hp
    rw [cutPower_eq s (by positivity) (hz _ p.2), Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + ‖v p‖) / 2 ≤ ‖v p‖ := by linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -s ≤ 0 by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at h2
    exact h2
  unfold softOuter
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((hs m (hn.trans hm)).mul_left n).tsum_sub ((hs n hn).mul_left m),
    div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [← div_eq_mul_inv]
  exact softPair_eq m n hℓ (hz _ p.2)

/-- The decomposition holds on an open neighbourhood, so it can be differentiated. -/
theorem frozen_decomposition (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
    (hx : x ∈ confs (voronoiUnion ℓ S) N) :
    frozenEnergy m n ℓ S =ᶠ[𝓝 x] (fun y => softEnergy m n ℓ S y + coreEnergy m n ℓ y) := by
  filter_upwards [Metric.ball_mem_nhds x (show 0 < ℓ/4 by positivity)] with y hy
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  have he : ∀ i, softOuter m n ℓ S (y i) =
      ∑' p : {p : Site // p ∉ S}, pot m n (y i - triPoint ℓ p.1) := by
    intro i
    refine softOuter_eq hn hm hℓ fun p hp => ?_
    have hd : ‖x i - y i‖ < ℓ / 4 := (norm_le_pi_norm (x - y) i).trans_lt hy
    linarith [frozen_gap hℓ (hx i) hp, norm_sub_le_norm_sub_add_norm_sub (x i) (y i) (triPoint ℓ p)]
  simp only [softEnergy, coreEnergy, frozenEnergy, he, Finset.sum_sub_distrib]
  ring

lemma coreEnergy_smooth (m n ℓ : ℝ) (hi : Function.Injective x) :
    ContDiffAt ℝ ∞ (coreEnergy m n ℓ) x := by
  unfold coreEnergy
  refine contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_)
  by_cases he : i = j
  · subst j
    simp only [sub_self]
    exact contDiffAt_const
  have hz : x i - x j ≠ 0 := sub_ne_zero.mpr (hi.ne he)
  have hv : ContDiffAt ℝ ∞ (fun y : Fin N → Plane => y i - y j) x := by fun_prop
  have hp (s : ℝ) : ContDiffAt ℝ ∞ (fun y : Fin N → Plane => ‖y i - y j‖ ^ s) x := by
    have hd := hv.norm ℝ hz
    refine (((hd.log (norm_ne_zero_iff.mpr hz)).mul (contDiffAt_const (c := s))).exp).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (norm_pos_iff.mpr hz))] with y hy
    exact Real.rpow_def_of_pos hy _
  exact (((contDiffAt_const.mul (hp (-m))).sub
    (contDiffAt_const.mul (hp (-n)))).div_const _).sub ((softPair_smooth m n ℓ).contDiffAt.comp x hv)

end LJ.Low
