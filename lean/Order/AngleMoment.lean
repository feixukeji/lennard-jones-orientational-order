import Order.MotionTest

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {G : Net b p y l q}
    {F : b.Space → ℝ} {a : Params} {n m : ℕ} {I : Finset (TestIndex b m)}

lemma contrast_moment (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (L : InputVec b →L[ℝ] Vec 4) {B : ℝ} (hb : 0 ≤ B)
    (dual : ∀ z, ‖L z‖^2 ≤ B*G.gradient false ((flatten b).symm z)) :
    Budget (probability (P.energy t)) (fun z => ‖L z‖^2) (4*B/c) := by
  have nn := div_nonneg hb hc.le
  have hess (x v : InputVec b) : ‖L v‖^2 ≤ B/c * Mod.D₂ (P.energy t) x v v := by
    have lower := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖v‖^2)).trans
      (lattice_lower bound hc hC P ht x v)
    refine (dual v).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lower nn))
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  have hk := P.regular ht
  have hp := probability_gibbs hk
  have := hp.1
  have component (j : Fin 4) :
      Budget (probability (P.energy t)) (fun z => ‖L z j‖^2) (B/c) := by
    let f := FinVol.coord L j
    have g : MemLp f 2 (probability (P.energy t)) := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        Orient.Couple.coord_L2 hk hp ((InnerProductSpace.toDual ℝ (InputVec b)).symm f)
    have mean : (∫ z, f z ∂probability (P.energy t)) = 0 := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        centered_mean_zero P ht ((InnerProductSpace.toDual ℝ (InputVec b)).symm f)
    have est (x v) : (fderiv ℝ f x v)^2 ≤ B/c * Mod.D₂ (P.energy t) x v v := by
      rw [f.fderiv,← sq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L v) j) 2).trans (hess x v)
    have bl := brascampLieb _ _ hk _ hp f f.contDiff g (fun _ => B/c) (integrable_const _)
      est (fun _ => nn)
    simp only [mean,sub_zero,integral_const,probReal_univ,one_smul] at bl
    simp only [Real.norm_eq_abs,sq_abs]
    exact ⟨g.integrable_sq,bl⟩
  rw [mul_div_assoc]
  simp_rw [EuclideanSpace.norm_sq_eq]
  simpa using Budget.sum (s := univ) (fun j _ => component j)

lemma field_energy (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hb : 0 < a.b) (hβ : 0 < a.β)
    (size : 1 ≤ a.b^2*a.β) (i : TestIndex b m)
    (chart : G.chartAt (G.root i.1) (8*2^i.2.1.val)) :
    Budget (probability (P.energy t)) (fun z => ‖G.operator a i z‖^2) (256/c) := by
  rw [show (256:ℝ) = 4*64 by norm_num]
  refine contrast_moment bound hc hC P ht (G.operator a i) (by norm_num) ?_
  intro z
  have scale : 1 ≤ a.b^2*a.β*2^i.2.1.val :=
    one_le_mul_of_one_le_of_one_le size (one_le_pow₀ (by norm_num))
  exact (G.contrast_dual hb hβ false chart i.2.2 ((flatten b).symm z)).trans
    (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) scale) (G.gradient_nn _ _))

end Orient.Vib.Pinned.Net
