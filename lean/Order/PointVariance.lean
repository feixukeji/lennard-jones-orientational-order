import Order.LogPoint
import Order.StrongWall

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l c C t : ℝ} {F : b.Space → ℝ}
   {a : Params} {G : Net b p y l a.analytic} {m : ℕ} {I : Finset (TestIndex b m)} {n : ℕ}

theorem point_variance (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (i : Fin b.free) :
    Cpl.Budget (probability (P.energy t))
      (fun z => ‖(flatten b).symm z i‖^2)
      (2*pointConstant * (1+log (1+depth p b.K l (y i))) / (c+t/6)) := by
  let L : InputVec b →L[ℝ] Plane :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b.free => Plane) i).comp
      (flatten b).symm.toContinuousLinearMap
  let B := pointConstant * (1+log (1+depth p b.K l (y i))) / (c+t/6)
  have pos : 0 < c+t/6 := by positivity
  have hd : 0 ≤ depth p b.K l (y i) :=
    div_nonneg (Real.iInf_nonneg (fun _ => p.sep_nonneg _ _)) hl.le
  have nn : 0 ≤ B := div_nonneg (mul_nonneg pointConstant_pos.le
    (add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right hd)))) pos.le
  have dual (x v : InputVec b) : ‖L v‖^2 ≤ B * Mod.D₂ (P.energy t) x v v := by
    refine (G.log_point hl low hq tc buf ok card pin fixed false ((flatten b).symm v) i).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (lattice_strong bound hc hC P ht x v) nn)
    rw [← mul_assoc B]
    unfold B
    rw [div_mul_cancel₀ _ pos.ne']
  have hk := P.regular ht
  have hp := probability_gibbs hk
  have := hp.1
  have component (j : Fin 2) :
      Cpl.Budget (probability (P.energy t)) (fun z => ‖L z j‖^2) B := by
    let f := FinVol.coord L j
    have g : MemLp f 2 (probability (P.energy t)) := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        Orient.Couple.coord_L2 hk hp ((InnerProductSpace.toDual ℝ (InputVec b)).symm f)
    have mean : (∫ z, f z ∂probability (P.energy t)) = 0 := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        centered_mean_zero P ht ((InnerProductSpace.toDual ℝ (InputVec b)).symm f)
    have est (x v) : (fderiv ℝ f x v)^2 ≤ B * Mod.D₂ (P.energy t) x v v := by
      rw [f.fderiv, ← sq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L v) j) 2).trans (dual x v)
    have w := brascampLieb _ _ hk _ hp f f.contDiff g (fun _ => B) (integrable_const _)
      est (fun _ => nn)
    simp only [mean, sub_zero, integral_const, probReal_univ, one_smul] at w
    simp only [Real.norm_eq_abs, sq_abs]
    exact ⟨g.integrable_sq, w⟩
  have total : Cpl.Budget (probability (P.energy t)) (fun z => ‖L z‖^2) (2*B) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    simpa using Cpl.Budget.sum (s := univ) (fun j _ => component j)
  exact total.mono (le_of_eq (by unfold B; ring))

end Orient.Vib.Pinned.Net
