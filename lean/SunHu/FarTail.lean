import SunHu.PeriodLoad

/-! Uniform bounds on discarded interactions, before summing over
the size of the new sector. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Real Set Topology
open scoped Classical
noncomputable section
namespace SunHu.Period

def tailK (p : Powers) := 8^3 * tailConst p

theorem tailK_pos (p : Powers) : 0 < tailK p :=
  mul_pos (by norm_num) (tailConst_pos _)

theorem far (p : Powers) {y z : Plane} {H : ℝ}
    (h : 2*‖z‖+4 ≤ H) (a : H ≤ ‖y‖) :
    |p.potential ‖z-y‖| ≤ tailK p/H^3*dcy 3 y := by
  have t := norm_le_norm_sub_add y z
  rw [norm_sub_rev] at t
  have g := norm_nonneg z
  have hp : 0 < H := by linarith
  have b : 1 ≤ ‖z-y‖ := by linarith
  have e : H*(1+‖y‖) ≤ 8*‖z-y‖^2 := by
    linarith [mul_le_mul (by linarith : H ≤ 2*‖z-y‖)
      (by linarith : 1+‖y‖ ≤ 4*‖z-y‖) (by positivity) (by positivity)]
  have k := pow_le_pow_left₀ (by positivity) e 3
  rw [mul_pow,mul_pow,←pow_mul] at k
  apply (tail6 p b).trans
  rw [dcy,rpow_neg (by positivity),show (1+‖y‖)^(3:ℝ) = (1+‖y‖)^3 by norm_num,
    tailK,←div_eq_mul_inv,←div_eq_mul_inv]
  have tp := tailConst_pos p
  have zp := zero_lt_one.trans_le b
  field_simp
  simpa only [show (2:ℕ)*3=6 by decide,mul_comm (8^3:ℝ)] using k

theorem field_trim {p : Powers} {Y : Config} {H : ℕ} (g : Good Y) {z : Plane}
    (b : 2*‖z‖+4 ≤ H) :
    |field p Y z - field p (trim Y H) z| ≤ tailK p/H^3*load Y := by
  let W : Window := ⟨Metric.closedBall 0 H,measurableSet_closedBall,H,Set.Subset.rfl⟩
  let B := Y.out W.carrier
  have eq : (W.points Y : Set Plane) = (trim Y H).1 := by
    rw [Window.coe_points,trim,Config.inn_carrier]
  have a := (W.points Y).hasSum (fun y => p.potential ‖z-y‖)
  rw [eq] at a
  have f : field p Y z = (∑ x ∈ W.points Y, p.potential ‖z-x‖) + field p B z :=
    sum_inside Y W (f:=fun x => p.potential ‖z-x‖)
      (Decays.vsum _ (good_decay _ g).1 z)
  have m : field p (trim Y H) z = ∑ x ∈ W.points Y, p.potential ‖z-x‖ := a.tsum_eq
  rw [f,m,add_sub_cancel_left]
  obtain ⟨q,s⟩ := good_sub (Y:=B) g (fun _ h => h.1)
  have k := tailK_pos p
  apply le_trans _ (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ tailK p/H^3))
  apply (Cutoff.dominated (f:=fun y : B.1 => p.potential ‖z-y.val‖)
    (HasSum.mul_left _ (Summable.hasSum q)) ?_).2
  intro y
  exact far p b (le_of_not_ge (fun e => y.property.2 (mem_closedBall_zero_iff.mpr e)))

theorem outer_trim {p : Powers} {Y : Config} {H k : ℕ} (g : Good Y)
    {x : Fin k → Plane} (b : ∀ i, 2*‖x i‖+4 ≤ H) :
    |outerV p.m p.n x Y - outerV p.m p.n x (trim Y H)| ≤
      k * (tailK p/H^3*load Y) := by
  simp only [outerV,dist_eq_norm,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    field,Powers.potential] using Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => field_trim (p:=p) g (b i))

end SunHu.Period

