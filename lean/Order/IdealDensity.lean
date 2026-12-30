import Order.IdealConvex
import Order.IdealCenter
import Orient.Swap.Str.Ideal

noncomputable section
open LJ Real MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def fieldDensity (a : Params) (U : Correction) (k : ℕ) (l : ℝ) (R : ℕ) (s Z : ℝ)
    {M : ℕ} (u : Field M) :=
  let e := convexEnergy a U k l M u
  if e = ⊤ then 0 else exp (s-e.toReal-pinEnergy R u-Z)

def idealConstant (r : Run) (j : ℕ) :=
  (r.a.M j:ℝ)^2 * (r.a.β*(r.a.μ-LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j)) +
    r.site (r.zeroBit j) (r.spacing j) - log r.a.β)

variable {a : Params} {U : Correction} {l c C : ℝ} {k M R j : ℕ} {s Z : ℝ}

lemma ideal_normalized (a : Params) (U : Correction) (j : ℕ)
    (pos : 0 < (run a U).ideal j) (fin : (run a U).ideal j ≠ ⊤) :
    let r := run a U
    (∫⁻ u : Field (a.M j), ENNReal.ofReal
      (fieldDensity a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.R j)
        (idealConstant r j) (logZ (r.ideal j)) u)) = 1 := by
  intro r
  let b := idealConstant r j
  let H := r.complete j (r.spacing j) (a.M j)
  let f := fun u => if H u = ⊤ then 0 else ENNReal.ofReal (exp (b-(H u).toReal-pinEnergy (a.R j) u))
  have e (u : Field (a.M j)) :
      ENNReal.ofReal (fieldDensity a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.R j) b
        (logZ (r.ideal j)) u) = (r.ideal j)⁻¹*f u := by
    change ENNReal.ofReal (if H u = ⊤ then 0 else exp (b-(H u).toReal-pinEnergy (a.R j) u-
      logZ (r.ideal j))) = _
    unfold f
    by_cases ht : H u = ⊤
    · simp [ht]
    have hp := ENNReal.toReal_pos (show r.ideal j ≠ 0 from pos.ne') fin
    rw [ite_eq_right ht,ite_eq_right ht,logZ,exp_sub,exp_log hp,
      ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_toReal fin,div_eq_mul_inv,mul_comm]
  simp only [← show idealConstant r j = b from rfl] at e
  simp only [e]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr pos.ne')]
  exact ENNReal.inv_mul_cancel pos.ne' fin

lemma pin_meas (R M : ℕ) : Measurable (pinEnergy R (M := M)) :=
  (((Vib.mean (pinSet R M)).continuous_of_finiteDimensional.norm.pow 2).div_const 2).measurable

lemma fieldDensity_meas (p : Vib.Mod.Valid a U l c C M) (k R : ℕ) (s Z : ℝ) :
    Measurable (fieldDensity a U k l R s Z (M := M)) := by
  have m := Vib.energy_meas p.margin p.reg.choose_spec k M
  exact Measurable.ite (measurableSet_eq_fun m measurable_const) measurable_const
    ((((measurable_const.sub m.ennreal_toReal).sub (pin_meas R M)).sub_const _).exp)

lemma fieldDensity_nn (u : Field M) : 0 ≤ fieldDensity a U k l R s Z u := by
  unfold fieldDensity
  dsimp only
  split <;> [exact le_rfl; exact (exp_pos _).le]

lemma energy_move (a : Params) (U : Correction) (k : ℕ) (l : ℝ)
    (hm : 0 < M) (v : Lattice) (u : Field M) :
    convexEnergy a U k l M (Vib.FinVol.move hm v u) = convexEnergy a U k l M u := by
  simp only [convexEnergy,smoothEnergy,Vib.FinVol.shifted,
    show ∀ i, Vib.FinVol.move hm v u i = u (Vib.FinVol.translation hm v i) from fun _ => rfl]
  refine congrArg₂ (· + ·) (congrArg ENNReal.ofReal ?_) ?_
  · exact Fintype.sum_equiv (Vib.FinVol.translation hm v) _ _ (fun _ => rfl)
  exact Fintype.sum_equiv (Vib.FinVol.translation hm v) _ _ (fun _ => rfl)

private lemma pin_decomp (H : Field M → ℝ≥0∞) (s Z : ℝ) (R : ℕ) (u : Field M) :
    ENNReal.ofReal (if H u = ⊤ then 0 else exp (s-(H u).toReal-pinEnergy R u-Z)) =
      (if H u = ⊤ then 0 else ENNReal.ofReal (exp (s-(H u).toReal-Z))) *
      ENNReal.ofReal (exp (-‖Vib.mean (pinSet R M) u‖^2/2)) := by
  split
  · simp
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  have eq : pinEnergy R u = ‖Vib.mean (pinSet R M) u‖^2/2 := rfl
  rw [eq]
  exact congrArg ENNReal.ofReal (congrArg exp (by ring))

private lemma centered_dist {H : Field M → ℝ≥0∞} (hp : (pinSet R M).Nonempty)
    (hm : 0 < M) (mh : Measurable H) (unif : ∀ u d, H (Vib.shift u d) = H u)
    (reindex : ∀ v u, H (Vib.FinVol.move hm v u) = H u) (s Z : ℝ) :
    let density := fun u => if H u = ⊤ then 0 else exp (s-(H u).toReal-pinEnergy R u-Z)
    let μ := Couple.weighted volume density
    Integrable id μ → (∫ u, u ∂μ) = 0 := by
  intro density μ int
  let w := fun u => if H u = ⊤ then 0 else ENNReal.ofReal (exp (s-(H u).toReal-Z))
  have e : μ = volume.withDensity (fun u => w u * ENNReal.ofReal
      (exp (-‖Vib.mean (pinSet R M) u‖^2/2))) := by
    exact congrArg (volume.withDensity) (funext (pin_decomp H s Z R))
  have m : Measurable w := by
    exact Measurable.ite (measurableSet_eq_fun mh measurable_const) measurable_const
      (((measurable_const.sub mh.ennreal_toReal).sub_const _).exp.ennreal_ofReal)
  have tr (u d) : w (Vib.shift u d) = w u := by simp only [w,unif]
  have move (v u) : w (Vib.FinVol.move hm v u) = w u := by simp only [w,reindex]
  have b := pin_center hp m hm tr move
  dsimp only at b
  rw [← e] at b
  have hi (i : Vib.Sites M) : Integrable (fun u => u i) μ :=
    (ContinuousLinearMap.proj i : Field M →L[ℝ] LJ.Plane).integrable_comp int
  funext i
  rw [MeasureTheory.eval_integral (f := fun u => u) hi i,b hi i,Pi.zero_apply]

theorem density_center (p : Vib.Mod.Valid a U l c C M) (hp : (pinSet R M).Nonempty)
    (int : Integrable id (Couple.weighted volume (fieldDensity a U k l R s Z (M := M)))) :
    (∫ u : Field M, u ∂Couple.weighted volume (fieldDensity a U k l R s Z)) = 0 := by
  have hm : 0 < M := by obtain ⟨i,_⟩ := hp; exact (Nat.zero_le _).trans_lt i.1.isLt
  exact centered_dist hp hm (Vib.energy_meas p.margin p.reg.choose_spec k M)
    (Vib.energy_shift a U k l) (energy_move a U k l hm) s Z int

end Orient.Swap.Str
