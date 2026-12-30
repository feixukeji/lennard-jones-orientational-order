import Order.PairSlots

noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

theorem pair_score (w : Window) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      (G : Net b p y l a.analytic) (θ : G.Angles) (s : G.Sites) {v : Lattice}, v ≠ 0 →
      ∀ h : InputVec b, let f := fun x => G.pairScore θ s v x h
      ContDiff ℝ 1 f ∧
      (∀ μ : Measure (InputVec b), MemLp id 2 μ → MemLp f 2 μ) ∧
      ∀ x z, |fderiv ℝ f x z| ≤ K/‖pt v‖^8 * ‖G.shiftRead θ s h v‖ * ‖G.naturalRead s z v‖ := by
  obtain ⟨B,hb,decay⟩ := Mod.pair_decay w
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [decay,domains w] with a bound dom
  intro l hl b p y G θ s v hv h f
  let F := pair a (triPoint l v)
  let L := G.sampleMap false s v
  let d := G.tiltMap θ s v h
  let M := B/‖pt v‖^8
  have mn : 0 ≤ M := by unfold M; positivity
  have mar := dom.margin l hl
  have diag := bound l hl v hv
  have sm : ContDiff ℝ 2 F := (pair_smooth mar (Mod.tri_le hv l)).of_le (by norm_num)
  have df := sm.fderiv_right (m := 1) (by norm_num)
  have sf : ContDiff ℝ 1 f := (df.comp L.contDiff).clm_apply (contDiff_const (c := d))
  refine ⟨sf,?_,?_⟩
  · intro μ hm
    have image : MemLp L 2 μ := L.lipschitzWith.comp_memLp (map_zero L) hm
    refine image.of_le_mul (c := M*‖d‖) sf.continuous.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,mul_right_comm _ ‖d‖]
    exact Mod.pair_force mar (Mod.tri_le hv l) mn diag (L x) d
  intro x z
  have deriv : fderiv ℝ f x z = Mod.D₂ F (L x) (L z) d := by
    have chain := ((df.differentiable_one (L x)).hasFDerivAt.comp x L.hasFDerivAt).clm_apply
      (hasFDerivAt_const d x)
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using!
      congrArg (fun T : InputVec b →L[ℝ] ℝ => T z) chain.fderiv
  have dir : G.shiftRead θ s h v = d := (G.tiltMap_apply θ s v h).symm
  rw [deriv,dir,mul_div_assoc,mul_right_comm _ ‖d‖]
  refine Mod.joint_cross sm.contDiffAt mn (norm_nonneg (L z)) (norm_nonneg d) (L z) d ?_
  intro c e
  refine (diag _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) mn)
  simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (c • L z) (e • d)

end Orient.Vib.Pinned.Net
