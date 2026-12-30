import Order.ResponseTable

/-! Dependence on the spacing before adding either the mass or walls.
Both extra terms are independent of the spacing and the correction. -/
noncomputable section
open LJ Finset Real Filter Topology
namespace Orient.Vib.Mod
open Concrete FinVol

def listCostAt (a : Params) (U : Correction) (M : ℕ) (z : ℝ × Field M) :=
  totalList a U z - offset a U M z.1

def costAt (a : Params) (U : Correction) (M : ℕ) (z : ℝ × Field M) :=
  smoothEnergy a U z.1 z.2 - offset a U M z.1

variable {a : Params} {L H x δ : ℝ} {U W : Correction} {M : ℕ}

lemma cost_eq (m : Margin a x) (reg : Regular a.η L U) (hm : 0 < M) (u : Field M) :
    costAt a U M (x,u) = jointPairs a M (x,u) + listCostAt a U M (x,u) := by
  simp only [costAt,jointPairs,listCostAt,smooth_split,totalList_eq m reg hm,add_sub_assoc]

lemma cost_near (dom : Domain a) (hx : x ∈ interval a.w)
    (reg : Regular a.η L U) (hm : 0 < M) (u : Field M) :
    costAt a U M =ᶠ[𝓝 (x,u)] (fun z => jointPairs a M z + listCostAt a U M z) := by
  have ns : ∀ᶠ y : ℝ × Field M in 𝓝 (x,u), y.1 ∈ interval a.w :=
    continuous_fst.continuousAt.eventually
      ((show IsOpen (interval a.w) from isOpen_Ioo).eventually_mem hx)
  exact ns.mono fun y hy => cost_eq (dom.margin _ hy) reg hm _

lemma total_sub (a : Params) (U W : Correction) (M : ℕ) (z : ℝ × Field M) :
    totalList a (U-W) z = totalList a U z - totalList a W z := by
  unfold totalList
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [partList,terms,shielded,phi_sub]
  ring

lemma cost_change_near (dom : Domain a) (hx : x ∈ interval a.w)
    (reg : Regular a.η L U) (sm : Regular a.η H W) (hm : 0 < M) (u : Field M)
    (h : PlaneNorm a.η U δ) (g : PlaneNorm a.η W δ) (hd : 0 ≤ δ) (hr : 0 ≤ listRadius a) :
    (fun z => costAt a U M z - costAt a W M z) =ᶠ[𝓝 (x,u)] listCostAt a (U-W) M := by
  have near : ∀ᶠ z : ℝ × Field M in 𝓝 (x,u), a.η < z.1 := by
    have p := dom.margin _ hx
    exact continuous_fst.continuousAt.eventually (lt_mem_nhds
      (show a.η < x by linarith [p.gap,p.eta]))
  filter_upwards [cost_near dom hx reg hm u,cost_near dom hx sm hm u,near] with z e f d
  rw [e,f,add_sub_add_left_eq_sub,listCostAt,listCostAt,listCostAt,total_sub,
    offset,offset,offset,site_sub h g hd hd hr d]
  ring

def massScale (u : Field M) := sites M + edges u

lemma massScale_nn (u : Field M) : 0 ≤ massScale u := add_nonneg (sq_nonneg _) (edges_nn _)

lemma cost_size (w : Window) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → a.normBudget ≤ 1 → ∀ x ∈ interval a.w,
      ∀ M ≥ 4, ∀ u : Field M, |costAt a U M (x,u)| ≤ a.geometryBound*massScale u := by
  obtain ⟨c,C,_,_,forms⟩ := complete_forms w
  filter_upwards [forms,site_table w,geometry_large w C] with a p s hg
  intro U L reg norm hd h₁ x hx M hm u
  have ok := p _ _ reg norm x hx _ hm
  have nn := edges_nn u
  have cp := ok.forms.hi
  have h := ok.margin
  have e := s _ _ reg _ hd norm x (by linarith [h.eta,h.gap])
  have siteBound : |site a U x| ≤ a.geometryBound := by
    refine le_trans ?_ (mul_le_of_le_one_right (cp.le.trans hg) h₁)
    linarith only [e,abs_nonneg (deriv (site a U) x),abs_nonneg (deriv (deriv (site a U)) x)]
  have b (w v : Field M) : |D₂ (smoothEnergy a U x) w v v| ≤ C*edges v := by
    rw [abs_of_nonneg ((mul_nonneg ok.forms.lo.le (edges_nn _)).trans (ok.forms.bound w v).1)]
    exact (ok.forms.bound w v).2
  have ab := (control_energy ((smooth_energy h reg M).of_le (by norm_num)) cp.le
    (energy_origin h _ _) (stationary_origin h reg _) b u 0).1
  refine (abs_sub _ _).trans ?_
  have ns : 0 ≤ sites M := sq_nonneg _
  rw [offset,abs_mul,abs_of_nonneg ns,massScale]
  linarith only [ab,mul_le_mul_of_nonneg_left siteBound ns,mul_le_mul_of_nonneg_right hg nn,
    mul_nonneg cp.le nn]

lemma changed_cost_size (w : Window) :
    ∀ᶠ a in table w, ∀ U W L H, Regular a.η L U → Regular a.η H W →
      PlaneNorm a.η U a.normBudget → PlaneNorm a.η W a.normBudget → 0 ≤ a.normBudget →
      ∀ δ, 0 ≤ δ → PlaneNorm a.η (U-W) δ → ∀ x ∈ interval a.w, ∀ {M : ℕ} (u : Field M),
        |costAt a U M (x,u)-costAt a W M (x,u)| ≤ a.geometryBound*δ*massScale u := by
  filter_upwards [change_field w,difference_site w,domains w] with a b s dom
  intro U W L H reg sm f g hn δ hd norm x hx M u
  have m := dom.margin _ hx
  have e := s _ _ _ _ _ reg sm f g hn _ hd norm x (by linarith [m.eta,m.gap])
  have u₁ := (le_add_of_nonneg_right (abs_nonneg _)).trans e
  have w := (b.2 U W _ _ reg sm _ hd norm x hx u 0).1
  have ns : 0 ≤ sites M := sq_nonneg _
  unfold costAt
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  simp only [offset,← mul_sub,abs_mul,abs_of_nonneg ns,massScale]
  linarith only [w,mul_le_mul_of_nonneg_left u₁ ns]

end Orient.Vib.Mod
