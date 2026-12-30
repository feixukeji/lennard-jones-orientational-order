import Order.SectorSpace
import Order.JetMotion
import Order.SectorPartialsChart
import Orient.Evo.Packing

/-! Labelled coordinate derivatives and the norm on the sector space. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete Swap.Jet

def sectorWords (r : Run) (j : ℕ) (p : Period) (w : Cloud → ℝ) (M : ℝ) :=
  (∀ X, |w X| ≤ M) ∧ ∀ X, r.sectorOK j p X →
    let g := fun u => w (Run.move p u X)
    Here X id 7 g M ∧
    ∀ ops : Swap.Word, ops.length ≤ 7 → (∀ o ∈ ops, Allowed X o) →
      ContinuousAt (Run.partials ops g) id

open SectorPartials SectorSpace in
theorem sector_partials {r : Run} {j : ℕ} {p : Period} (hη : 0 < r.a.η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : Cloud → ℝ) (M : ℝ),
      (sectorWords r j p w M → sectorBound r j p w (K*M)) ∧
      (sectorBound r j p w M → sectorWords r j p w M) := by
  obtain ⟨N, hN, pack⟩ := card_bound p hη
  have one : 1 ≤ (1+N*2)^7 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  refine ⟨(1+N*2)^7, one, fun w M => ⟨?_, ?_⟩⟩
  · intro h
    have nn : 0 ≤ M := (abs_nonneg _).trans (h.1 ∅)
    refine ⟨fun X => (h.1 X).trans (le_mul_of_one_le_left nn one), ?_⟩
    intro k x σ hx hσ
    have data (y) (hy : y ∈ domain r p k) : Data M y 7 (readSector p σ w) :=
      tuple_data hη hy (h.2 _ (cloud_valid hy hσ))
    have hs := domain_open r p k
    obtain ⟨smooth, bound⟩ := to_bound hs nn data
    refine ⟨smooth.contDiffAt (hs.mem_nhds hx), fun m hm => (bound x hx m hm).trans ?_⟩
    have ok := cloud_valid (r := r) (p := p) (x := x) (j := j) hx hσ
    have le := pack _ ok.1 (fun a ha => (ok.2 a ha).1)
    rw [cloud_card hη hx] at le
    gcongr
  intro h
  exact ⟨h.1, fun X hX => cloud_data hη hX h⟩

end Orient.Evo
