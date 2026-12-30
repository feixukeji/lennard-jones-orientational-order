import Order.TraceCover

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
    {a : Params} {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {n : ℕ}

theorem component_variance (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (s : G.Sites) :
    (∫ z, ‖G.components false ((flatten b).symm z) s‖^2 ∂probability (P.energy t)) ≤ 1/t := by
  simp only [components, LinearIsometryEquiv.norm_map]
  by_cases active : s.1 ∈ G.ext.active
  case neg =>
    simp only [G.at_pin _ _ active, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), integral_zero]
    positivity
  obtain ⟨i,_,hi⟩ := mem_image.mp active
  simp only [← hi, G.at_map]
  let L : InputVec b →L[ℝ] Plane :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b.free => Plane) i).comp
      (flatten b).symm.toContinuousLinearMap
  let B := (2*t)⁻¹
  have nn : 0 ≤ B := by unfold B; positivity
  have dual (x v : InputVec b) : ‖L v‖^2 ≤ B * Mod.D₂ (P.energy t) x v v := by
    have proj : ‖L v‖^2 ≤ ‖v‖^2 := by
      rw [← unflatten_mass]
      exact single_le_sum (f := fun j => ‖(flatten b).symm v j‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    refine proj.trans ?_
    unfold B
    rw [le_inv_mul_iff₀ (by positivity)]
    exact (le_add_of_nonneg_left (mul_nonneg hc.le (G.gradient_nn _ _))).trans
      (lattice_lower bound hc hC P ht x v)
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
  exact total.2.trans_eq (by unfold B; field_simp)

end Orient.Vib.Pinned.Net
