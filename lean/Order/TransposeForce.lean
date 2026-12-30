import Order.StationaryForce
import Order.ForceData

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

theorem transpose_force {M : ℕ} {a : Params} {U : Correction} {x L t K : ℝ}
    (m : Margin a x) (reg : Regular a.η L U) (ht : 0 < t) (n top k : ℕ) (d : Plane)
    (j : Sites M) :
    let P := measure (regularBase a U top x n (M := M)) t
    let D := siteForce a U x k d
    (∀ r, Budget P (fun z => ∑ i, (D r i z)^2) K) →
    Budget P (fun z => ∑ r, (D r j z)^2) K := by
  intro P D pay
  have int (r i : Sites M) : Integrable (fun z => (D r i z)^2) P := by
    have sm : ContDiff ℝ 6 (item a U x k r) := correction_smooth m reg k r
    have cont : Continuous (D r i) :=
      ((sm.continuous_fderiv (by norm_num)).comp (pack M).symm.continuous).clm_apply
        continuous_const
    exact (pay r).1.mono_nonneg (cont.pow 2).aestronglyMeasurable
      (.of_forall fun z => sq_nonneg _) (.of_forall fun z =>
        single_le_sum (f := fun s => (D r s z)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have hm : 0 < M := (Nat.zero_le _).trans_lt j.1.isLt
  obtain ⟨v,hv,inj⟩ := inverse_translations hm j
  refine ⟨integrable_finsetSum _ (fun r _ => int r j),le_trans (le_of_eq ?_) (pay j).2⟩
  rw [integral_finsetSum _ (fun r _ => int r j),integral_finsetSum _ (fun i _ => int j i)]
  refine Fintype.sum_bijective _ inj.bijective_of_finite _ _ ?_
  intro r
  have eq := stationary_force m reg ht n top k d hm j (v r)
  dsimp only at eq
  rw [hv] at eq
  exact eq

end Orient.Vib.Mod
