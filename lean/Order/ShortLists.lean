import Order.SmallLists
import Orient.Vib.Mod.Average

noncomputable section
open LJ Finset Real
namespace Orient.Vib.Mod
open Concrete

def partialLists {M : ℕ} (a : Params) (U : Correction) (x : ℝ) (S : Finset ℕ)
    (u : Field M) := ∑ k ∈ S, ∑ i, item a U x k i u

variable {a : Params} {U : Correction} {x L δ : ℝ} {M : ℕ} {S : Finset ℕ}

private lemma item_regular (m : Margin a x) (reg : Regular a.η L U) (k : ℕ) (i : Sites M) :
    ContDiff ℝ 2 (item a U x k i) :=
  (correction_smooth m reg k i).of_le (by norm_num)

private lemma layer_regular (m : Margin a x) (reg : Regular a.η L U) (k : ℕ) :
    ContDiff ℝ 2 (fun z : Field M => ∑ i, item a U x k i z) :=
  ContDiff.sum fun i _ => item_regular m reg k i

private lemma avgH_finset {ι : Type} (T : Finset ι) (g : ι → Field M → ℝ)
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (X Y v w : Field M) :
    avgH (fun u => ∑ i ∈ T, g i u) X Y v w = ∑ i ∈ T, avgH (g i) X Y v w := by
  have first : fderiv ℝ (fun u => ∑ i ∈ T, g i u) =
      fun u => ∑ i ∈ T, fderiv ℝ (g i) u :=
    funext fun u => fderiv_fun_sum fun i _ => (hg i).differentiable (by norm_num) u
  have smooth (i) := (hg i).fderiv_right (m := 1) (by norm_num)
  have second (u : Field M) :
      D₂ (fun z => ∑ i ∈ T, g i z) u = ∑ i ∈ T, D₂ (g i) u := by
    unfold D₂
    rw [first]
    exact fderiv_fun_sum (A := fun i => fderiv ℝ (g i)) fun i _ => (smooth i).differentiable_one u
  have cont (i) : Continuous (fun t => D₂ (g i) (line X Y t)) :=
    ((smooth i).continuous_fderiv one_ne_zero).comp (by unfold line; fun_prop)
  unfold avgH
  simp_rw [second]
  rw [MeasureTheory.integral_finsetSum T (fun i _ => (cont i).integrableOn_Icc)]
  simp only [_root_.sum_apply]

theorem partialLists_smooth (m : Margin a x) (reg : Regular a.η L U) :
    ContDiff ℝ 2 (partialLists a U x S (M := M)) := by
  exact ContDiff.sum fun k _ => layer_regular m reg k

theorem partial_chord (m : Margin a x) (reg : Regular a.η L U) (X Y v w : Field M) :
    avgH (partialLists a U x S) X Y v w =
      ∑ k ∈ S, ∑ i, avgH (item a U x k i) X Y v w := by
  unfold partialLists
  rw [avgH_finset S (fun k z => ∑ i, item a U x k i z) (layer_regular m reg)]
  exact sum_congr rfl fun k _ => avgH_finset univ (item a U x k) (item_regular m reg k) X Y v w

theorem partial_low (m : Margin a x) (reg : Regular a.η L U) (hr : 0 ≤ listRadius a)
    (hd : 0 ≤ δ) (b : ListBound a U x δ M) (hs : S ⊆ levels a M) (X Y v : Field M) :
    -(5*(δ*pathCost (listRadius a)*edges v)) ≤ avgH (partialLists a U x S) X Y v v := by
  have bound (u : Field M) :
      |D₂ (partialLists a U x S) u v v| ≤ 5*(δ*pathCost (listRadius a)*edges v) := by
    unfold partialLists
    rw [hess_sum S (fun k z => ∑ i, item a U x k i z) (fun k _ => layer_regular m reg k)]
    simp_rw [fun k => hess_sum univ (item a U x k) (fun i _ => item_regular m reg k i) u v]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk =>
      list_sum hr hd b k (hs hk) u v).trans ?_)
    rw [← sum_mul]
    have hp : 0 ≤ pathCost (listRadius a) := by unfold pathCost; positivity
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hd hp) (edges_nn v))
    exact (sum_le_sum_of_subset_of_nonneg (hs.trans (filter_subset _ _))
      (fun _ _ _ => by positivity)).trans (Cpl.geometric (by norm_num) (by norm_num) _)
  have smooth : ContDiff ℝ 2 (partialLists a U x S (M := M)) :=
    ContDiff.sum fun k _ => layer_regular m reg k
  exact (avgH_bounds smooth X Y v (fun t _ => abs_le.mp (bound (line X Y t)))).1

end Orient.Vib.Mod
