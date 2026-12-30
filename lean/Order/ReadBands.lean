import Order.BandCompare

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib
open Concrete Cpl FinVol

def MassPath.chart {d k : ℕ} {K : Vec d → ℝ} (P : MassPath K)
    {t : ℝ} (ht : 0 < t) (A : Vec k →ₗᵢ[ℝ] Vec d) : Law d k where
  K := P.energy t
  P := probability (P.energy t)
  A := A
  smooth := P.regular ht
  gibbs := probability_gibbs (P.regular ht)
  mean u := Pinned.centered_mean_zero P ht (A u)

namespace Block
variable {N d : ℕ}

lemma trace_read (M : ℕ) (f : Lattice → Fin N) (U : Law d (N*2)) :
    bandTrace M f U =
      (∑ v ∈ square (patchSize M), ∫ z, ‖field f (evaluate U.A z) v‖^2 ∂U.P) /
        (patchSize M:ℝ)^2 := by
  have int (v : Lattice) :
      Integrable (fun z => ‖field f (evaluate U.A z) v‖^2) U.P := by
    simp only [EuclideanSpace.norm_sq_eq,field_apply,evaluate_apply,Real.norm_eq_abs,sq_abs]
    exact integrable_finsetSum _ fun i _ =>
      (Couple.coord_L2 U.smooth U.gibbs (U.A (Mod.axis (f v) i))).integrable_sq
  unfold bandTrace Band.avg
  rw [← integral_finsetSum _ (fun j _ => (levels M f j).integrable U),
    ← integral_finsetSum _ (fun v _ => int v),← integral_div]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Band.power,← evaluate_apply,level_mass,← sum_div,parseval]
  rfl

end Block
end Orient.Vib
