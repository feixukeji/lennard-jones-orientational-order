import Order.VolumeEnergyDefs

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin

def activeBranch {k : ℕ} (o : Op k) (x : Args k) (f : SectorFn k)
    (g : Args k → ℝ) (H : SectorFn k) (W : ℝ) :=
  0 < g x ∧
  (∃ s : Set (Args k), IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ 7 g s) ∧
  (∃ s : Set (Args k), IsOpen s ∧ x ∈ s ∧ SmoothOn 7 s H) ∧
  (∀ᶠ y in 𝓝 x, ∀ T, f y T = g y * Real.exp (H y T)) ∧
  (∀ T, |g x| * Real.exp (H x T) ≤ W) ∧
  ∀ T, |mixed [o] (fun y _ => g y) x Finset.univ| * Real.exp (H x T) ≤ W

end Orient.Evo.Volume
