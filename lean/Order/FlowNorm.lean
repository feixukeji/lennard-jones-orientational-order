import Order.FlowTerms
import Order.FlowSources
import Order.FlowBootstrap

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

theorem physical_sources : Uniform D fun r _ =>
    ∀ j, r.Input j → ∀ p : Period, r.a.radius j ≤ p.L → sources r j p := by
  intro w
  obtain ⟨P,hp,product⟩ := Flow.weighted_exponential
  filter_upwards [Flow.flow_terms w hp product,Flow.sources_of_terms w (2^7*P)
    (one_le_mul_of_one_le_of_one_le (by norm_num) hp)] with a terms source
  exact fun n v c U hu j hi p h => source n v c U hu j hi p h (terms n v c U hu j hi p h)

theorem flow_norms : Uniform D fun r _ =>
    ∀ j, r.Input j → ∀ p : Period, r.a.radius j ≤ p.L →
      ∀ t ∈ Icc (0:ℝ) 1, working r j p t ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 6 → periodOp r p (r.flow j t - r.U j) k (expense r j k)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 7 → periodOp r p (r.flow j t) k (r.size j k + expense r j k)) := by
  intro w
  filter_upwards [minL_le w,sector_evolution w,physical_sources w] with a lo flow source
  intro n v c U hu j hi p hp
  obtain ⟨sol,strong⟩ := flow n v c U hu j hi
  exact flow_bootstrap n v c hu hi (lo j) hp sol (strong p hp) (source n v c U hu j hi p hp)

end Orient.Evo
