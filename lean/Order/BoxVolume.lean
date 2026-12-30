import Order.SmallLists

noncomputable section
open LJ MeasureTheory Set Real
namespace Orient.Vib.Mod
open Concrete FinVol

theorem unit_box (M : ℕ) :
    MeasurableSet {u : Field M | ∀ i, ‖u i‖ ≤ 1} ∧
    1 ≤ volume.real {u : Field M | ∀ i, ‖u i‖ ≤ 1} ∧
    volume {u : Field M | ∀ i, ‖u i‖ ≤ 1} ≠ ⊤ := by
  have box : {u : Field M | ∀ i, ‖u i‖ ≤ 1} =
      univ.pi (fun _ : Fin M × Fin M => Metric.closedBall (0 : Plane) 1) := by
    ext u
    simp [Set.mem_pi]
  rw [box]
  refine ⟨MeasurableSet.univ_pi fun _ => measurableSet_closedBall,?_⟩
  rw [measureReal_def,volume_pi_pi]
  simp only [EuclideanSpace.volume_closedBall_fin_two,ENNReal.ofReal_one,one_pow,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    ← ENNReal.ofReal_pow Real.pi_pos.le]
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact ⟨one_le_pow₀ (by linarith [Real.pi_gt_three]),ENNReal.ofReal_ne_top⟩

end Orient.Vib.Mod
