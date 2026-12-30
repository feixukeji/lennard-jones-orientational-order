import LJLow.CrKernel

/-!
# Section 11.2. Existence of the smooth cutoffs

At each point the infinite product for the wall agrees on a neighbourhood
with a translate of one of finitely many smooth functions. This gives a
derivative bound uniform in the set of mobile sites.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

theorem cutoffs_exist : ∃ θ₀ θ₁ : ℝ → ℝ, Cutoffs θ₀ θ₁ ∧
    ContDiff ℝ ∞ (fun t => √(1 - θ₁ t)) := by
  let f := fun t : ℝ => Real.smoothTransition ((t ^ 2 - 1) / (5 / 4))
  let g := fun t : ℝ => 1 - Real.smoothTransition (20 * (t - 0.85))
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ fun t : ℝ => (t ^ 2 - 1) / (5 / 4))
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 20 * (t - 0.85)))
  have h0 : ∀ t, 0 ≤ g t := fun _ => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have h1 : ∀ t, g t ≤ 1 := fun _ => sub_le_self _ (Real.smoothTransition.nonneg _)
  refine ⟨fun t => 1 - f t, fun t => 1 - g t ^ 2,
    ⟨contDiff_const.sub hf, contDiff_const.sub (hg.pow 2), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ => ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · exact fun t => ⟨sub_nonneg.mpr (pow_le_one₀ (h0 t) (h1 t)), sub_le_self _ (sq_nonneg _)⟩
  · intro t ht
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    unfold f
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · intro t ht
    have h := pow_le_pow_left₀ (by norm_num) ht 2
    rw [sq_abs] at h
    unfold f
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · intro t ht
    unfold g
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · intro t ht
    unfold g
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · simpa only [sub_sub_cancel, Real.sqrt_sq (h0 _)] using hg

private noncomputable def wallFactor (ℓ : ℝ) (x : Plane) :=
  Real.smoothTransition ((‖x‖ ^ 2 - (2 * ℓ) ^ 2) / (5 * ℓ ^ 2))

private lemma wallFactor_smooth (ℓ : ℝ) : ContDiff ℝ ∞ (wallFactor ℓ) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

variable {ℓ : ℝ}

private lemma wallFactor_zero (hℓ : 0 < ℓ) {x : Plane} (hx : ‖x‖ ≤ 2 * ℓ) : wallFactor ℓ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)) (by positivity))

private lemma wallFactor_one (hℓ : 0 < ℓ) {x : Plane} (hx : 3 * ℓ ≤ ‖x‖) : wallFactor ℓ x = 1 := by
  unfold wallFactor
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ (by positivity) hx 2]

noncomputable def wallFunction (ℓ : ℝ) (S : Finset Site) (x : Plane) : ℝ :=
  ∏ᶠ p : Site, if p ∉ S then wallFactor ℓ (x - triPoint ℓ p) else 1

private noncomputable def wallLocal (ℓ : ℝ) (F : Finset Site) (x : Plane) : ℝ :=
  ∏ p ∈ F, wallFactor ℓ (x - triPoint ℓ p)

private lemma wallLocal_smooth (ℓ : ℝ) (F : Finset Site) : ContDiff ℝ ∞ (wallLocal ℓ F) := by
  induction F using Finset.induction_on with
  | empty => unfold wallLocal; simp; exact contDiff_const
  | @insert a F ha ih =>
    have he : wallLocal ℓ (insert a F) = fun x =>
        wallFactor ℓ (x - triPoint ℓ a) * wallLocal ℓ F x := by funext x; simp [wallLocal, ha]
    rw [he]
    exact ((wallFactor_smooth ℓ).comp (contDiff_id.sub contDiff_const)).mul ih

private lemma wall_local_eq (hℓ : 0 < ℓ) (S T : Finset Site)
    (hT : ∀ v, ‖triPoint ℓ v‖ ≤ 4 * ℓ → v ∈ T) (q : Site) {x : Plane}
    (hx : ‖x - triPoint ℓ q‖ < ℓ) : wallFunction ℓ S x =
      wallLocal ℓ (T.filter fun v => v + q ∉ S) (x - triPoint ℓ q) := by
  let f := fun p => if p ∉ S then wallFactor ℓ (x - triPoint ℓ p) else 1
  have hs : Function.mulSupport f ⊆ (T.image (· + q) : Finset Site) := by
    intro p hp
    have h : ‖x - triPoint ℓ p‖ < 3 * ℓ := by
      by_contra! hc
      exact hp (by simp [f, wallFactor_one hℓ hc])
    refine Finset.mem_image.mpr ⟨p - q, hT _ ?_, sub_add_cancel _ _⟩
    rw [triPoint_sub']
    have h1 := norm_sub_le (x - triPoint ℓ q) (x - triPoint ℓ p)
    rw [sub_sub_sub_cancel_left] at h1
    linarith
  unfold wallFunction wallLocal
  rw [finprod_eq_prod_of_mulSupport_subset f hs, Finset.prod_image (add_left_injective q).injOn,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold f
  rw [triPoint_add', add_comm (triPoint ℓ v), ← sub_sub]

theorem wallCuts_exist (hℓ : 0 < ℓ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ S : Finset Site, WallCut ℓ C S (wallFunction ℓ S) := by
  have hf : {p | ‖triPoint ℓ p‖ ≤ 4 * ℓ}.Finite := by
    simpa only [add_zero, mem_closedBall_zero_iff] using
      Local.finite_lattice hℓ (A := Metric.closedBall 0 (4 * ℓ)) Metric.isBounded_closedBall 0
  let T := hf.toFinset
  have hT : ∀ p, ‖triPoint ℓ p‖ ≤ 4 * ℓ → p ∈ T := fun _ h => hf.mem_toFinset.mpr h
  have he : ∀ F : Finset Site, ∃ C, ∀ x ∈ Metric.closedBall (0 : Plane) ℓ,
      ‖fderiv ℝ (wallLocal ℓ F) x‖ ≤ C := fun F =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((wallLocal_smooth ℓ F).continuous_fderiv (by simp)).continuousOn
  choose b hb using he
  obtain ⟨C, hc⟩ := (T.powerset.image b).exists_le
  refine ⟨max C 0, le_max_right _ _, fun S => ?_⟩
  have hl : ∀ x, ∃ q : Site, ‖x - triPoint ℓ q‖ < ℓ ∧
      wallFunction ℓ S =ᶠ[𝓝 x] (fun y => wallLocal ℓ (T.filter fun v => v + q ∉ S) (y - triPoint ℓ q)) := by
    intro x
    obtain ⟨q, hq⟩ := exists_near hℓ x
    have h : ‖x - triPoint ℓ q‖ < ℓ := by linarith
    refine ⟨q, h, ?_⟩
    have hc' : Continuous fun y => ‖y - triPoint ℓ q‖ := by fun_prop
    filter_upwards [(hc'.tendsto x).eventually (gt_mem_nhds h)] with y hy
    exact wall_local_eq hℓ S T hT q hy
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨q, _, hq⟩ := hl x
    exact ((wallLocal_smooth ℓ _).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hq
  · intro x
    unfold wallFunction
    refine finprod_induction (· ∈ Icc (0 : ℝ) 1) ⟨zero_le_one, le_rfl⟩
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩) ?_
    intro p
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x p hp hx
    obtain ⟨q, hq, heq⟩ := hl x
    rw [heq.eq_of_nhds, wallLocal]
    have h1 := norm_sub_le (x - triPoint ℓ q) (x - triPoint ℓ p)
    rw [sub_sub_sub_cancel_left] at h1
    refine Finset.prod_eq_zero (i := p - q) (Finset.mem_filter.mpr
      ⟨hT _ (by rw [triPoint_sub']; linarith), by simpa⟩) ?_
    rw [triPoint_sub', sub_sub_sub_cancel_right]
    exact wallFactor_zero hℓ hx
  · intro x hx
    have h : ∀ p : Site, (if p ∉ S then wallFactor ℓ (x - triPoint ℓ p) else 1) = 1 := by
      intro p
      split_ifs with hp
      · rfl
      · exact wallFactor_one hℓ (hx p hp)
    simp [wallFunction, h]
  · intro x
    obtain ⟨q, hq, heq⟩ := hl x
    rw [heq.fderiv_eq, fderiv_comp_sub]
    refine (hb _ _ (mem_closedBall_zero_iff.mpr hq.le)).trans ((hc _ ?_).trans (le_max_left _ _))
    exact Finset.mem_image.mpr ⟨_, Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩

end LJ.Low
