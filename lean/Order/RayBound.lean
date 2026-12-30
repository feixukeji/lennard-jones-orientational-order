import Order.JointPair
import Order.RayLine
import Order.EdgeAlgebra

noncomputable section
open LJ Real Set
namespace Orient.Vib.Mod
open Concrete

private lemma ray_edges {B : ℝ} (hb : 1 ≤ B) (s : ℝ) :
    ∃ D > 0, ∀ {M : ℕ} (x h : ℝ) (u v : Field M), 0 < x → x⁻¹ ≤ B →
      let w := (s/x) • u
      let y := (s/x) • (v - (h/x) • u)
      edges w ≤ D*edges u ∧ h^2*edges w + edges y ≤ D*(h^2*edges u + edges v) := by
  let A := 1 + s^2*B^2
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A*(1+2*B^2), by positivity, ?_⟩
  intro M x h u v hx bx w y
  have sq : (x⁻¹)^2 ≤ B^2 := pow_le_pow_left₀ (inv_pos.mpr hx).le bx _
  have scale : (s/x)^2 ≤ A := by
    rw [div_eq_mul_inv, mul_pow]
    exact (mul_le_mul_of_nonneg_left sq (sq_nonneg s)).trans (le_add_of_nonneg_left zero_le_one)
  have hw : edges w ≤ A*edges u := by
    unfold w
    rw [edges_smul]
    exact mul_le_mul_of_nonneg_right scale (edges_nn u)
  have hv : edges v + edges ((h/x) • u) ≤ B^2 * (h^2*edges u + edges v) := by
    rw [edges_smul, div_eq_mul_inv, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg h) (edges_nn u)),
      mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 2)) (edges_nn v)]
  have hy : edges y ≤ A * (2 * (B^2 * (h^2*edges u + edges v))) := by
    unfold y
    rw [edges_smul]
    exact mul_le_mul scale ((edges_sub _ _).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))) (edges_nn _) ha.le
  refine ⟨hw.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right ha.le (le_add_of_nonneg_right (by positivity))) (edges_nn u)), ?_⟩
  linarith only [hy, mul_le_mul_of_nonneg_left hw (sq_nonneg h), mul_nonneg ha.le (edges_nn v)]

theorem ray_bound {B C : ℝ} (hb : 1 ≤ B) (hc : 0 < C) (s : ℝ) :
    ∃ K > 0, ∀ {M : ℕ} {F : Field M → ℝ}, ContDiff ℝ 2 F →
      F 0 = 0 → fderiv ℝ F 0 = 0 → (∀ u v, |D₂ F u v v| ≤ C*edges v) →
      ∀ (x h : ℝ) (u v : Field M), 0 < x → x⁻¹ ≤ B →
      let f := fun t : ℝ => F ((s/(x+t*h)) • (u+t • v))
      ∃ d e, Line f d e ∧ |f 0| ≤ K*edges u ∧
        |h| * |d| ≤ K*(h^2*edges u+edges v) ∧ |e| ≤ K*(h^2*edges u+edges v) := by
  obtain ⟨D,hd,bound⟩ := ray_edges hb s
  have bp := zero_lt_one.trans_le hb
  let K := (1+2*B)*(C*D)
  have le : C*D ≤ K := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro M F sm orig stat hess x h u v hx bx f
  let w := (s/x) • u
  let y := (s/x) • (v - (h/x) • u)
  let d := fderiv ℝ F w y
  let T := h^2*edges u + edges v
  have nn : 0 ≤ T := add_nonneg (mul_nonneg (sq_nonneg _) (edges_nn _)) (edges_nn _)
  obtain ⟨hw, joint⟩ := bound x h u v hx bx
  have line : Line f d (D₂ F w y y - 2*(h/x)*d) :=
    ((Line.along (sm.contDiffAt (x := w)) y).clock (h/x)).congr
      ((rescaled_ray u v hx s h).fun_comp F)
  have energy : C*(h^2*edges w + edges y) ≤ C*D*T := by
    rw [mul_assoc C D]
    exact mul_le_mul_of_nonneg_left joint hc.le
  have force : |h| * |d| ≤ C*D*T :=
    (control_force sm hc.le orig stat hess w y h).trans energy
  refine ⟨_, _, line, ?_, force.trans (mul_le_mul_of_nonneg_right le nn), ?_⟩
  · rw [show f 0 = F w by simp [f,w]]
    refine (control_energy sm hc.le orig stat hess w y).1.trans ?_
    calc
      _ ≤ C*edges w := half_le_self (mul_nonneg hc.le (edges_nn _))
      _ ≤ C*(D*edges u) := mul_le_mul_of_nonneg_left hw hc.le
      _ ≤ K*edges u := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right le (edges_nn _)
  have second : |D₂ F w y y| ≤ C*D*T :=
    (hess w y).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg h) (edges_nn w))) hc.le).trans energy)
  have accel : |2*(h/x)*d| ≤ 2*B*(C*D*T) := by
    calc
      _ = 2*x⁻¹*(|h| * |d|) := by
        rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
          abs_of_pos (inv_pos.mpr hx)]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left bx (by norm_num)) force
        (by positivity) (by positivity)
  refine (abs_sub _ _).trans ((add_le_add second accel).trans_eq ?_)
  change C*D*T + 2*B*(C*D*T) = K*T
  unfold K
  ring

end Orient.Vib.Mod
