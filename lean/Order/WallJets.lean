import Orient.Swap.Wall
import Orient.Swap.Raw.Point
import Order.WallJetsEnds
import Order.WallJetsUniform

noncomputable section
open LJ Set Filter Real Topology
open scoped Classical ContDiff
namespace Orient.Swap.Jet

def ScalarCutoff (f : ℝ → ℝ) :=
  ContDiff ℝ 8 f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
    ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧ ∀ i : ℕ, i ≤ 8 → ∀ x,
      |iteratedDeriv i f x| ≤ K * (1+|log (f x)|)^m * f x

theorem wall_jets : ScalarCutoff wallWeight ∧ ScalarCutoff (fun x => 1-wallWeight x) := by
  have lo (x : ℝ) : 0 ≤ wallWeight x := (WallJets.weight_relative x).nn.self_of_nhds
  have hi (x : ℝ) : 0 ≤ 1-wallWeight x := (WallJets.complement_relative x).nn.self_of_nhds
  refine ⟨⟨WallJets.smooth WallJets.weight_relative,
    fun x => ⟨lo x,sub_nonneg.mp (hi x)⟩,
    WallJets.uniform WallJets.weight_relative WallJets.flat⟩,
    WallJets.smooth WallJets.complement_relative,
    fun x => ⟨hi x,sub_le_self _ (lo x)⟩,
    WallJets.uniform WallJets.complement_relative ?_⟩
  intro x hx
  obtain ⟨c,h⟩ := WallJets.flat x hx
  exact ⟨1-c,h.mono fun _ e => congrArg (1-·) e⟩

end Orient.Swap.Jet
