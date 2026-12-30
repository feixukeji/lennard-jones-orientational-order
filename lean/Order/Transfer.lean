import Order.Phase
import Order.PeriodicMoment
import Order.PeriodicLaw
import Order.Support
import Orient.Design.Timing

/-! §9.1. Charge the edits on the physical torus, use uniform translations
for the terminal comparison, then return to the unshifted Gibbs weight. -/
noncomputable section
open MeasureTheory Filter Topology Set LJ LJ.Local
open scoped Classical
namespace Orient
open Concrete

namespace Phase

lemma flag_mean (J : Measure Output) [IsProbabilityMeasure J] :
    Integrable (fun a => penalty a.2.2.2) J ∧
    (∫ a, penalty a.2.2.2 ∂J) = J.real {x | x.2.2.2 = true} := by
  let B := {x : Output | x.2.2.2 = true}
  have m : MeasurableSet B := measurable_snd.snd.snd (measurableSet_singleton true)
  have e : (fun a : Output => penalty a.2.2.2) = B.indicator (1 : Output → ℝ) := by
    funext a
    simp [penalty,indicator,B]
  rw [e]
  exact ⟨(integrable_const _).indicator m,integral_indicator_one m⟩

lemma transfer_bound {η L : ℝ} (he : 0 < η) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r : Run) (j : ℕ) (p : Period) (s : ℕ), 0 < s →
      8 < p.L → 0 < r.a.β → η = r.a.η → 0 < r.a.ℓ → r.a.ℓ ≤ L →
      0 < r.a.q → r.a.q ≤ 1/1000 → r.a.tol j ≤ r.a.q/10 →
      |r.spacing j-r.a.ℓ| ≤ r.a.q/10*r.a.ℓ →
      (∀ᵐ x ∂r.paths j p, p.lift x.2.1 = x.2.1) →
      r.Coupling j p → r.Few j p →
      let P := p.gas r.a.w.m r.a.w.n r.a.β r.a.μ
      ∀ C ≥ K, loss r.a.ℓ r.a.q s P ≤ C *
        ((∫ S, errorSq r.a.ℓ r.a.q S ∂P) + 1/r.a.β + r.probBad j p) := by
  obtain ⟨K,hK,deter⟩ := deterministic he hL
  refine ⟨K,hK,?_⟩
  intro r j p s hs hp hb heq hl top hq sm ht drift lift h few P C hC
  let J := r.paths j p
  obtain ⟨prob,law,bill,terminal,_⟩ := h
  have : IsProbabilityMeasure J := prob
  have hn : 2 < r.a.w.n := by linarith [r.a.w.hn]
  have st : Stationary P := p.gas_stationary (by linarith) hn r.a.w.hm hb
  have : IsProbabilityMeasure (p.gas r.a.w.m r.a.w.n r.a.β r.a.μ) := st.prob
  have hn' := (p.gas_count_lp (μ := r.a.μ) hp hn r.a.w.hm hb).integrable one_le_two
  have sq : r.a.q ≤ 1/100 := by linarith
  obtain ⟨idef,edef⟩ := loss_mean hl sq st hn' hs
  have ie : Integrable (errorSq r.a.ℓ r.a.q) P :=
    hn'.mono_nonneg (errorSq_meas _ _).aestronglyMeasurable
      (ae_of_all _ fun _ => (errorSq_bounds _ (show r.a.q ≤ 1 by linarith) _).1)
      (ae_of_all _ fun _ => (errorSq_bounds _ (show r.a.q ≤ 1 by linarith) _).2)
  obtain ⟨d,hw,ha,hd⟩ := p.fundamental_window
  obtain ⟨i₁,e₁⟩ := average_first st law d.uniform (SunHu.defect_meas _ _ _) idef
  obtain ⟨i₂,e₂⟩ := average_first st law d.uniform (errorSq_meas _ _) ie
  obtain ⟨i₃,e₃⟩ := flag_mean J
  let F (x : Output) := ∫ z, errorSq r.a.ℓ r.a.q ((p.lift x.1).shift z) ∂d.uniform
  let G (x : Output) := (x.2.2.1 : ℝ) / p.area
  let H (x : Output) := penalty x.2.2.2
  have iF : Integrable F J := i₂
  have iG : Integrable G J := bill.div_const _
  have iH : Integrable H J := i₃
  have a : (∫ x, ∫ z, SunHu.defect r.a.ℓ r.a.q s ((p.lift x.1).shift z) ∂d.uniform ∂J)
      ≤ ∫ x, (K*s^2) * (F x+G x+H x) ∂J := by
    refine integral_mono_ae i₁ (((iF.add iG).add iH).const_mul _) ?_
    filter_upwards [lift,terminal] with x hx h
    obtain ⟨b,sep,clean⟩ := h
    have a : SunHu.Rigid.Separated η (d.extend x.2.1) := by
      rw [hd,hx,heq]
      exact fun _ hi _ hj ne => by rw [← dist_eq_norm]; exact (sep _ hi _ hj ne).le
    have f (nb : x.2.2.2 = false) : SunHu.Rigid.Clean r.a.ℓ r.a.q (d.extend x.2.1) := by
      rw [hd,hx]
      exact fun y hy => (cyclic_iff hl sq _ y hy).mp
        (change_spacing _ hl hq sm ht drift (clean nb) y hy)
    have le := deter _ _ hl top hq sm s hs d x.1 x.2.1 x.2.2.1 x.2.2.2
      ((changes_card hw x.1 x.2.1).trans_le b) a f
    simp only [SunHu.Evo.Period.randomize,hd,ha] at le
    simpa only [F,G,H,error_eq hl sq] using le
  have iFG : Integrable (fun x => F x + G x) J := iF.add iG
  rw [e₁,edef,integral_const_mul,integral_add iFG iH,integral_add iF iG] at a
  have eG : (∫ x, G x ∂J) = r.charge j p := integral_div _ _
  rw [eG,show (∫ x, F x ∂J) = _ from e₂,show (∫ x, H x ∂J) = _ from e₃] at a
  have le : loss r.a.ℓ r.a.q s P ≤ K *
      ((∫ S, errorSq r.a.ℓ r.a.q S ∂P) + r.charge j p + r.probBad j p) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (s:ℝ)^2)
    rw [← mul_assoc,mul_comm ((s:ℝ)^2) K]
    exact a
  have nn : (0:ℝ) ≤ ∫ S, errorSq r.a.ℓ r.a.q S ∂P := integral_nonneg fun _ =>
    (errorSq_bounds _ (show r.a.q ≤ 1 by linarith) _).1
  have np : 0 ≤ r.probBad j p := measureReal_nonneg
  exact le.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right few.1 _) _) hK.le).trans
    (mul_le_mul_of_nonneg_right hC (by positivity)))

end Phase

theorem squareTransfer : SquareTransfer D := by
  intro _ _ w
  apply table_iff.mpr
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/1000))] with q hq sm
  change 0 < q at hq
  filter_upwards [self_mem_nhdsWithin] with η he
  change 0 < η at he
  intro L _ Ct _ ct _
  have ha := Gen.spacing_pos (hn w) w.hm
  obtain ⟨K,hK,bound⟩ := Phase.transfer_bound he ha
  filter_upwards [knobs_large (by decide : 23 < 26) K,
    knobs_large (by decide : 7 < 26) (10/q)] with u hu hτ
  have hc := hK.trans hu
  have small : (u 7)⁻¹ ≤ q/10 := by
    simpa using inv_anti₀ (by positivity : 0 < 10/q) hτ.le
  have t : Tendsto (fun β : ℝ => u 23 * Real.log β / β) atTop (𝓝 0) := by
    have k : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (r := (1:ℝ)) one_pos).tendsto_div_nhds_zero
    simpa only [mul_div_assoc,mul_zero] using k.const_mul (u 23)
  filter_upwards [t.eventually (ge_mem_nhds (show 0 < q/10 * (u 23)⁻¹ by positivity))]
    with β hβ
  intro x hx ha' hv cold U _ s hs
  let r := D.run (sample w q η L Ct ct u β x) U
  have num : Numeric r.a := ha'
  have pos := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans hx.1)
  have hpos : (u 23)⁻¹ ≤ r.a.ℓ := by
    apply (inv_le_iff_one_le_mul₀' hc).mpr
    exact num.pos x ⟨hv.2.2.2.2.1.le,hv.2.2.2.2.2.1.le⟩
  filter_upwards [eventually_ge_atTop 8] with j hj
  intro sp p ref cp few
  have hp : 8 < p.L := by
    have e : (j:ℝ)+1 ≤ p.L := by
      rw [show p.L = r.a.M j * r.spacing j from ref]
      exact cold.2.2.2.2.2.2.2.2.2 j _ (sp.1 j le_rfl).1
    linarith [show (8:ℝ) ≤ j by exact_mod_cast hj]
  have tol : r.a.tol j ≤ q/10 := by
    have nn : 0 < r.a.τ := inv_pos.mpr (lt_trans (by positivity : 0 < 10/q) hτ)
    have le : r.a.τ ≤ q/10 := small
    unfold Params.tol
    nlinarith [show 0 ≤ r.a.τ*(1/((j:ℝ)+1)) by positivity]
  have drift : |r.spacing j-r.a.ℓ| ≤ q/10*r.a.ℓ :=
    (sp.1 j le_rfl).2.1.trans (hβ.trans (mul_le_mul_of_nonneg_left hpos (by positivity)))
  exact bound r j p s hs hp cold.1 rfl pos (Exp.ell_le (hn w) w.hm hx.1.le)
    hq sm tol drift (paths_lift _ p j) cp few _ hu.le

end Orient
