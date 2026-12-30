import Order.JointPairJet
import Order.LineRemainder

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem pair_offset (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ R ≥ r, ∀ z u q : Plane, R ≤ ‖z‖ → R ≤ ‖z+u‖ →
      |pair a (z+u) q - pair a z q - fderiv ℝ (pairJoint a) (z,q) (u,0)| ≤
        A/R^8 * (‖u‖/R*‖q‖)^2 := by
  obtain ⟨B, hb, jet⟩ := pair_jet w (half_pos hr)
  refine ⟨1024*B, by positivity, ?_⟩
  filter_upwards [jet] with a bound
  intro R hR z u q hz hu
  have rp := hr.trans_le hR
  have base := (half_le_self hr.le).trans hR
  have decay {d : ℝ} {y : Plane} (hd : 0 < d) (hy : d ≤ ‖y‖) :
      B/‖y‖^8 ≤ B/d^8 :=
    div_le_div_of_nonneg_left hb.le (pow_pos hd 8) (pow_le_pow_left₀ hd.le hy 8)
  have speed {d : ℝ} {y : Plane} (hd : 0 < d) (hy : d ≤ ‖y‖) :
      ‖u‖/‖y‖*‖q‖ ≤ ‖u‖/d*‖q‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (norm_nonneg _) hd hy) (norm_nonneg _)
  obtain ⟨sm, val, diff⟩ := bound z (base.trans hz) q
  rcases le_or_gt ‖u‖ (R/2) with small | large
  · let F (t : ℝ) := pair a (z+t • u) q
    have first : deriv F 0 = fderiv ℝ (pairJoint a) (z,q) (u,0) := by
      simpa only [F, pairJoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero] using (Line.along sm (u,0)).first.deriv
    have start : F 0 = pair a z q := by simp [F]
    have finish : F 1 = pair a (z+u) q := by simp [F]
    rw [← first, ← start, ← finish]
    apply line_remainder
    intro t ht
    have step : ‖t • u‖ ≤ R/2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans small
    have dist : R/2 ≤ ‖z+t • u‖ := by
      have tri := norm_sub_le (z+t • u) (t • u)
      rw [add_sub_cancel_right] at tri
      linarith only [tri, step, hz]
    obtain ⟨reg, _, at_t⟩ := bound (z+t • u) (by linarith only [hR, dist]) q
    refine ⟨_, _, (Line.along reg (u,0)).congr (.of_forall fun s => ?_), ?_⟩
    · simp only [F, pairJoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, add_smul, add_assoc]
    have second := (at_t u 0).2
    rw [norm_zero, zero_add] at second
    refine second.trans ((mul_le_mul (decay (half_pos rp) dist)
      (pow_le_pow_left₀ (by positivity) (speed (half_pos rp) dist) 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_)
    rw [div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  have val₀ := val.trans (mul_le_mul_of_nonneg_right (decay rp hz) (sq_nonneg _))
  have val₁ := (bound (z+u) (base.trans hu) q).2.1.trans
    (mul_le_mul_of_nonneg_right (decay rp hu) (sq_nonneg _))
  have first := (diff u 0).1
  rw [norm_zero, zero_add] at first
  have slope := first.trans (mul_le_mul (mul_le_mul_of_nonneg_right (decay rp hz) (norm_nonneg q))
    (speed rp hz) (by positivity) (by positivity))
  have ratio : 1/2 ≤ ‖u‖/R := (le_div_iff₀ rp).mpr (by linarith only [large])
  have coarse : 2 + ‖u‖/R ≤ 1024*(‖u‖/R)^2 := by
    linarith only [ratio, sq_nonneg (‖u‖/R - 1/2)]
  have total := add_le_add ((abs_sub _ _).trans (add_le_add val₁ val₀)) slope
  refine (abs_sub _ _).trans (total.trans ?_)
  calc
    _ = B/R^8*‖q‖^2*(2 + ‖u‖/R) := by ring
    _ ≤ B/R^8*‖q‖^2*(1024*(‖u‖/R)^2) := mul_le_mul_of_nonneg_left coarse (by positivity)
    _ = _ := by ring

end Orient.Vib.Mod
