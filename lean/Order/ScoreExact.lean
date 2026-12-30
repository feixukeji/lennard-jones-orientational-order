import Order.RotationTest

noncomputable section
open LJ Real Finset Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

theorem score_exact (w : Window) :
    ∀ᶠ a in table w, ∀ {b : Record} {p : Period} {y : b.Space} {l L : ℝ} {U : Correction}
      (G : Net b p y l a.analytic), Margin a (l/2) → Regular a.η L U →
      PlaneNorm a.η U a.normBudget → ∀ (θ : G.Angles) (k : ℕ) (s : G.Sites)
      (x h v : InputVec b),
      let T := listRadius a*2^k
      let P := (4/63:ℝ)^k * patchMax T (G.shiftRead θ s h)
      |G.listScore a U θ k s x h| ≤ P ∧
      |fderiv ℝ (fun z => G.listScore a U θ k s z h) x v| ≤
        P * patchMax T (G.naturalRead s v) := by
  filter_upwards [Mod.guard_table w] with a est
  intro b p y l L U G mar reg norm θ k s x h v T P
  let H := patchMax T (G.shiftRead θ s h)
  let M := patchMax T (G.naturalRead s v)
  have hn : 0 ≤ H := patchMax_nn _ _
  have mn : 0 ≤ M := patchMax_nn _ _
  have hl : 0 < l := by linarith only [mar.eta, mar.gap]
  have sep : Apart (l/2) (triPoint l + (0 : Patch)) (insert 0 (offsets T)) := by
    rw [add_zero]
    exact tri_apart (half_lt_self hl) _
  have zero {D : ℝ} (hd : 0 ≤ D) : ∀ j ∈ insert 0 (offsets T), ‖(0 : Patch) j‖ ≤ D := by
    intro j _
    rwa [Pi.zero_apply, norm_zero]
  have shift := patchMax_le T (G.shiftRead θ s h)
  have step := est mar reg norm k (G.naturalRead s x) 0
  constructor
  · rw [G.listScore_eval mar reg]
    exact (step (G.shiftRead θ s h) H (G.natural_zero s x) rfl (G.shift_zero θ s h)
      sep hn (zero hn) shift).2.1
  have change (t : ℝ) :
      |G.listScore a U θ k s (x+t • v) h - G.listScore a U θ k s x h| ≤ |t| * (P*M) := by
    have size : 0 ≤ |t| * M := mul_nonneg (abs_nonneg _) mn
    have small (j) (hj : j ∈ insert 0 (offsets T)) :
        ‖(t • G.naturalRead s v) j‖ ≤ |t| * M := by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (patchMax_le T _ j hj) (abs_nonneg _)
    have diff := (step (t • G.naturalRead s v) (|t| * M) (G.natural_zero s x) rfl
      (by simp [G.natural_zero]) sep size (zero size) small).2.2
      0 (G.shiftRead θ s h) H rfl (G.shift_zero θ s h) hn (zero hn) shift
    rw [add_zero] at diff
    rw [G.listScore_eval mar reg, G.listScore_eval mar reg, G.natural_linear]
    exact diff.trans_eq (by change _ = |t| * ((4/63:ℝ)^k * H * M); ring)
  have df := (G.listScore_smooth mar reg θ k s h).differentiable_one x
  have along := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Mod.Line.affine x v 0) (by simp)
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp along).abs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul, abs_inv]
  exact (inv_mul_le_iff₀ (abs_pos.mpr ne)).mpr (change t)

end Orient.Vib.Pinned.Net
