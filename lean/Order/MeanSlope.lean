import Order.ReferenceSlope

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Mod
open Concrete FinVol

theorem mean_slope (w : Window) :
    ∀ᶠ a in table w, ∀ r : Run, r.a = a → a.Valid → a.normBudget ≤ 1 →
      ∀ j, r.Input j → ∀ l ∈ interval a.w, ∀ M ≥ 4, ∀ n : ℕ,
      let top := a.topBit j
      let μ := measure (regularBase a (r.U j) top l n (M := M)) (startMass M)
      let f := fun z : Vec (dim M) => deriv (fun x => smoothEnergy a (r.U j) x ((pack M).symm z)) l
      Integrable f μ ∧
        (model a M (r.zeroBit j) top n l).slope / sites M =
          deriv (site a (r.zeroBit j)) l - (∫ z, f z ∂μ)/sites M := by
  obtain ⟨_, _, _, _, forms⟩ := complete_forms w
  filter_upwards [Pinned.half_margin w, forms, cost_table w, slope_table w, difference_lists w]
    with a margins form cost slope lists
  intro r eq val small j inp l hl M hm n top μ f
  let V := r.zeroBit j
  let E := model a M V top n l
  have ref : ReferenceInput r V := zero_input (r := r) (by rwa [eq]) inp j le_rfl
  have norm := reference_norm ref
  obtain ⟨L, _, reg, _⟩ := ref.1
  rw [eq] at reg norm
  have hn : 0 ≤ a.normBudget := val.2.2.2.2.2.2.2.2.2.2.1.le
  have mp : 0 < M := by omega
  have p := form V L reg norm l hl M hm
  have sm (u : Field M) := (cost V L reg norm hn small M hm l hl u).1
  have actual := (score_budget p mp top n (by positivity : 0 ≤ 3*a.geometryBound^2) sm
    (slope V L reg norm hn small M hm l hl)).1
  have same (x : ℝ) (u : Field M) : smoothEnergy a V x u = smoothEnergy a (r.U j) x u := by
    simp only [V, smoothEnergy, remainder, phi_blank]
  have law : E.P = μ := by
    have base : regularBase a V top l n (M := M) = regularBase a (r.U j) top l n := by
      funext u
      simp only [regularBase, same]
    unfold E μ
    rw [(p.model_eq mp top n).1.2, base]
  have half := margins.2.2 l hl
  have mar : Margin a l :=
    ⟨half.eta, by linarith only [half.eta, half.gap], half.beta, half.tol, half.small⟩
  have ds : HasDerivAt (offset a V M) (sites M * deriv (site a V) l) l :=
    ((site_regular mar lists.1 reg norm hn).differentiableAt (by norm_num)).hasDerivAt.const_mul _
  have formula : f = fun z => sites M * deriv (site a V) l - E.score z := by
    funext z
    let u := (pack M).symm z
    have split : (fun x => smoothEnergy a (r.U j) x u) =
        fun x => costAt a V M (x,u) + offset a V M x := by
      funext x
      simp only [costAt, same, sub_add_cancel]
    obtain ⟨sc, deriv_cost, _⟩ := partial_derivatives _ u (sm u)
    have dc := (sc.differentiableAt (by norm_num)).hasDerivAt
    rw [deriv_cost] at dc
    change deriv (fun x => smoothEnergy a (r.U j) x u) l =
      sites M * deriv (site a V) l - (model a M V top n l).score z
    rw [split, actual z, sub_neg_eq_add]
    exact (dc.add ds).deriv.trans (add_comm _ _)
  have : IsProbabilityMeasure E.P := E.prob
  have ne : sites M ≠ 0 := by unfold sites; positivity
  rw [← law, formula]
  refine ⟨(integrable_const _).sub E.int, ?_⟩
  rw [Ensemble.slope, integral_sub (integrable_const _) E.int, integral_const,
    probReal_univ, one_smul, sub_div, mul_div_cancel_left₀ _ ne, sub_sub_cancel]

end Orient.Vib.Mod
