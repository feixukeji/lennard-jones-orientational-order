import Order.ItemOrigin

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Mod
open Concrete FinVol

theorem stationary_force {M : ℕ} {a : Params} {U : Correction} {x L t : ℝ}
    (m : Margin a x) (reg : Regular a.η L U) (ht : 0 < t) (n top k : ℕ) (d : Plane)
    (hm : 0 < M) (j : Sites M) (v : Lattice) :
    let P := measure (regularBase a U top x n (M := M)) t
    let D := fun r s z => fderiv ℝ (item a U x k r) ((pack M).symm z) (atom s d)
    (∫ z, (D (translation hm v j) j z)^2 ∂P) =
      (∫ z, (D j ((translation hm v).symm j) z)^2 ∂P) := by
  intro P D
  have along (r s : Sites M) (u : Field M) :
      D r s (pack M u) = deriv (fun b : ℝ => item a U x k r (u+b • atom s d)) 0 := by
    have smooth : ContDiffAt ℝ 2 (item a U x k r) u :=
      ((correction_smooth m reg k r).of_le (by norm_num)).contDiffAt
    unfold D
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (Line.along smooth (atom s d)).first.deriv.symm
  have shift (u : Field M) :
      item a U x k (translation hm v j) u = item a U x k j (move hm v u) := by
    apply congrArg (remainder a U x k)
    funext w
    simp only [relative,FinVol.shifted,show move hm v u j = u (translation hm v j) from rfl]
  have path (u : Field M) (b : ℝ) :
      move hm v (u+b • atom j d) = move hm v u + b • atom ((translation hm v).symm j) d := by
    ext1 i
    simp only [move,Function.comp_apply,Pi.add_apply,Pi.smul_apply,atom,Equiv.eq_symm_apply]
  have force (u : Field M) :
      D (translation hm v j) j (pack M u) =
        D j ((translation hm v).symm j) (pack M (move hm v u)) := by
    rw [along,along]
    exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun b => by rw [shift,path])
  have H := regular_homogeneous m reg top n M
  have mp := move_volume hm v
  have inj : Function.Injective (move hm v) := by
    intro u w eq
    ext1 i
    obtain ⟨i,rfl⟩ := (translation hm v).surjective i
    exact congrFun eq i
  have change := mp.integral_comp (mp.measurable.measurableEmbedding inj)
    (fun u => (D j ((translation hm v).symm j) (pack M u))^2 *
      weighted (regularBase a U top x n) t u)
  simp only [H.weighted_move,← force] at change
  unfold P
  rw [expectation H.toWeight ht,expectation H.toWeight ht,change]

end Orient.Vib.Mod
