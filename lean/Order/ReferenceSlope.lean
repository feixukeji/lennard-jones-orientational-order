import Order.OffsetFibre

noncomputable section
open LJ Real Filter MeasureTheory Topology
namespace Orient.Vib.Mod
open Concrete FinVol

theorem reference_slope : Uniform D fun r _ => ∀ j, r.Input j →
    let x := r.spacing j
    ∀ ε > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop,
      |(model r.a M (r.zeroBit j) (r.a.topBit j) n x).slope / sites M -
        deriv (r.F j) x| ≤ ε := by
  intro w
  obtain ⟨_, _, _, _, forms⟩ := complete_forms w
  filter_upwards [parameters_uniform 1 one_pos w, traces_uniform w, responses_uniform w,
    domains w, forms] with a pars traces responses dom form
  intro num val cold U hu j inp x ε he
  let r := D.run a U
  let V := r.zeroBit j
  let k := r.a.topBit j
  have hv : ReferenceInput r V := zero_input (r := r) val inp j le_rfl
  have hx : x ∈ interval a.w := dom.extend (ref_mem a U val j)
  obtain ⟨A, resp⟩ := responses num val cold U hu
  have est : Estimates r (interval a.w) A :=
    ⟨resp, control cold num dom.margin (traces num val cold U hu)⟩
  have outer : Tendsto (fun M => deriv (approx r V k M) x) atTop (𝓝 (deriv (r.F j) x)) := by
    rw [F_eq]
    exact (est.smooth_limit hv k).2 x hx
  obtain ⟨B, hB, _, param⟩ := pars num val cold U hu
  have bn := zero_le_one.trans hB
  have spacing : ∀ᶠ M in atTop, ∀ᶠ n in atTop,
      FinVol.Spacing (model a M V k n) (interval a.w) (sites M) B := param.1 V hv k
  filter_upwards [spacing, eventually_ge_atTop (4 : ℕ),
    Metric.tendsto_nhds.mp outer _ (half_pos he)] with M space hm near
  have mp : 0 < M := by omega
  have sz : 0 < sites M := by unfold sites; positivity
  obtain ⟨L, _, reg, _⟩ := hv.1
  have values (y : ℝ) (hy : y ∈ interval a.w) :
      Tendsto (fun n => pressure (model a M V k n) (sites M) y) atTop
        (𝓝 (approx r V k M y)) :=
    (form V L reg (reference_norm hv) y hy M hm).limit mp U k
  have inner := (limit_smooth (J := interval a.w) (f := approx r V k M)
    (F := fun n => pressure (model a M V k n) (sites M)) (convex_Ioo _ _) isOpen_Ioo
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) bn)
    (space.mono fun _ h => h.smooth midpointTransport isOpen_Ioo sz bn) values).2 x hx
  filter_upwards [space, Metric.tendsto_nhds.mp inner _ (half_pos he)] with n sp close
  rw [Real.dist_eq] at near close
  rw [(sp.derivative midpointTransport isOpen_Ioo hx).deriv] at close
  exact (abs_sub_le _ (deriv (approx r V k M) x) _).trans
    ((add_le_add close.le near.le).trans_eq (add_halves ε))

end Orient.Vib.Mod
