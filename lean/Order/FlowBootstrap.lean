import Order.FlowBootstrapExtend

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

theorem flow_bootstrap {a : Params} {U : Correction} {j : ℕ} {p : Period}
    (n : Numeric a) (v : a.Valid) (c : a.Cold) (hu : a.Thin U)
    (hi : (run a U).Input j) (lo : a.minL j ≤ a.radius j) (hp : a.radius j ≤ p.L)
    (sol : solves (run a U) j ((run a U).flow j)) (strong : strongFlow (run a U) j p)
    (bound : sources (run a U) j p) :
    let r := run a U
    ∀ t ∈ Icc (0:ℝ) 1, working r j p t ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 6 → periodOp r p (r.flow j t - r.U j) k (expense r j k)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 7 → periodOp r p (r.flow j t) k (r.size j k + expense r j k)) := by
  intro r
  have h : FlowBootstrap.Control r j p := by
    refine ⟨hp, sol, strong, bound, FlowBootstrap.expense_pos n v c j, ?_, ?_⟩
    · intro k hk hk'
      exact (hi.1 j le_rfl).2.2 k hk hk' p (lo.trans hp)
    exact fun t X => flow_cut hu (by have := n.base; omega) j t p X
  have all := h.extend
  intro t ht
  have improved := h.improve ht (fun s hs => all s (Icc_subset_Icc_right ht.2 hs))
  exact ⟨all t ht, fun k hk le => h.of_increment ht hk (by omega) (improved.1 k le),
    fun k hk le => h.of_value hk le (improved.2 k)⟩

end Orient.Evo
