import Order.SpacingCost
import Order.SiteRegular
import Order.PartialSlope

/-! Quadratic control of joint changes of spacing and displacement.
The affine term of the correction was cancelled at fixed spacing. -/
noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {a : Params} {U W : Correction} {x L H δ : ℝ}

private lemma offset_line (sm : ContDiffAt ℝ 2 (site a U) x) (M : ℕ) (h : ℝ) :
    ∃ d, Line (fun t : ℝ => offset a U M (x+t*h)) d
      (sites M * (deriv (deriv (site a U)) x*h^2)) := by
  have s : Line (fun t : ℝ => site a U (x+t*h))
      (fderiv ℝ (site a U) x h) (D₂ (site a U) x h h) := Line.along sm h
  have b : D₂ (site a U) x 1 1 = deriv (deriv (site a U)) x := by
    have l : Line (fun t => site a U (x+t)) (fderiv ℝ (site a U) x 1)
        (D₂ (site a U) x 1 1) := by simpa only [smul_eq_mul,mul_one] using Line.along sm 1
    have shift : deriv (fun t => site a U (x+t)) = fun t => deriv (site a U) (x+t) :=
      funext (deriv_comp_const_add _ _)
    simpa only [shift,deriv_comp_const_add,add_zero] using l.second.deriv.symm
  have e : D₂ (site a U) x h h = deriv (deriv (site a U)) x * h^2 := by
    rw [← b]
    conv_lhs => rw [show h = h • (1:ℝ) by simp]
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [e] at s
  exact ⟨_,s.scale _⟩

lemma list_cost_table (w : Window) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → ∀ δ, 0 ≤ δ → PlaneNorm a.η U δ →
      ∀ x ∈ interval a.w, ∀ {M : ℕ} (u : Field M),
        ContDiffAt ℝ 2 (listCostAt a U M) (x,u) ∧ ∀ h v,
          |D₂ (listCostAt a U M) (x,u) (h,v) (h,v)| ≤
            2*a.geometryBound*δ*(h^2*massScale u+edges v) := by
  filter_upwards [list_table w,site_table w,domains w,difference_lists w,
    geometry_large w 1] with a f g dom rad big
  intro U L reg δ hd norm x hx M u
  have m := dom.margin _ hx
  have s := site_regular m rad.1 reg norm hd
  have j := joint_total m reg u
  have e : ContDiffAt ℝ 2 (fun z : ℝ × Field M => offset a U M z.1) (x,u) :=
    contDiffAt_const.mul (s.comp (x,u) (f := Prod.fst) contDiffAt_fst)
  have smooth : ContDiffAt ℝ 2 (listCostAt a U M) (x,u) := j.sub e
  refine ⟨smooth,?_⟩
  intro h v
  obtain ⟨d,l⟩ := offset_line s M h
  have r := (Line.along j (h,v)).sub l
  rw [(Line.along smooth (h,v)).second.unique r.second]
  have q := f _ _ reg _ hd norm _ m u v h
  have b := g _ _ reg _ hd norm x (by linarith [m.gap,m.eta])
  have nn : 0 ≤ sites M := sq_nonneg _
  have p : 0 ≤ a.geometryBound := zero_le_one.trans big
  refine (abs_sub _ _).trans ((add_le_add q le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg nn,abs_of_nonneg (sq_nonneg h),massScale]
  have cost := (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans b
  have eu := edges_nn u
  have ev := edges_nn v
  linarith only [mul_le_mul_of_nonneg_left cost
    (show 0 ≤ sites M*h^2 by positivity),
    show 0 ≤ a.geometryBound*δ*(2*h^2*edges u+edges v) by positivity]

theorem cost_table (w : Window) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → a.normBudget ≤ 1 → ∀ M ≥ 4, ∀ x ∈ interval a.w, ∀ u : Field M,
        ContDiffAt ℝ 2 (costAt a U M) (x,u) ∧ ∀ h v,
          |D₂ (costAt a U M) (x,u) (h,v) (h,v)| ≤
            3*a.geometryBound*(h^2*massScale u+edges v) := by
  filter_upwards [list_cost_table w,pair_table w,domains w,geometry_large w 1]
    with a l p dom big
  intro U L reg norm hd small M hm x hx u
  obtain ⟨s,q⟩ := l _ _ reg _ hd norm _ hx u
  obtain ⟨t,r⟩ := p _ hm _ hx u
  have e := cost_near dom hx reg (by omega : 0 < M) u
  have smooth := (t.add s).congr_of_eventuallyEq e
  refine ⟨smooth,?_⟩
  intro h v
  have path : Tendsto (fun b : ℝ => (x,u)+b • (h,v)) (𝓝 0) (𝓝 (x,u)) := by
    simpa using (Line.affine (x,u) (h,v) 0).continuousAt.tendsto
  have d := ((Line.along t (h,v)).add (Line.along s (h,v))).congr
    (g := fun b : ℝ => costAt a U M ((x,u)+b • (h,v))) (path.eventually e)
  rw [(Line.along smooth (h,v)).second.unique d.second]
  refine (abs_add_le _ _).trans ((add_le_add (r h v) (q h v)).trans ?_)
  have pos : 0 ≤ a.geometryBound := zero_le_one.trans big
  have em := massScale_nn u
  have en := edges_nn v
  have b := mul_le_of_le_one_right (show 0 ≤ a.geometryBound*(h^2*massScale u+edges v)
    by positivity) small
  unfold massScale at b ⊢
  linarith only [b,show 0 ≤ a.geometryBound*h^2*sites M by unfold sites; positivity]

end Orient.Vib.Mod
