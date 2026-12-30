import Order.GraphDrive

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ}
  {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ}
  {F : b.Space → ℝ}

theorem relative_budget (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (s : G.Sites) (v : Lattice) :
    Budget (probability (P.energy t)) (fun z => ‖G.sampleMap false s v z‖^2)
      (8/c * ‖pt v‖^2) := by
  let L := G.sampleMap false s v
  let B := 4*‖pt v‖^2/c
  have nn : 0 ≤ B := by unfold B; positivity
  have len : 2*(hex v:ℝ)^2 ≤ 4*‖pt v‖^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) (route_length v) 2, sq_nonneg ‖pt v‖]
  have dual (x w : InputVec b) : ‖L w‖^2 ≤ B * Mod.D₂ (P.energy t) x w w := by
    let u := (flatten b).symm w
    have lower : c*G.gradient false u ≤ Mod.D₂ (P.energy t) x w w :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖w‖^2)).trans
        (lattice_lower bound hc hC P ht x w)
    calc
      ‖L w‖^2 ≤ ∑ j : G.Sites, ‖G.diff false u j v‖^2 :=
        single_le_sum (f := fun j => ‖G.diff false u j v‖^2)
          (fun _ _ => sq_nonneg _) (mem_univ s)
      _ ≤ 2*(hex v:ℝ)^2*G.gradient false u := G.route_energy false u v
      _ ≤ 4*‖pt v‖^2*G.gradient false u := mul_le_mul_of_nonneg_right len (G.gradient_nn _ _)
      _ = B * (c*G.gradient false u) := by rw [← mul_assoc B, div_mul_cancel₀ _ hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left lower nn
  have hk := P.regular ht
  have hp := probability_gibbs hk
  have := hp.1
  have component (j : Fin 2) :
      Budget (probability (P.energy t)) (fun z => ‖L z j‖^2) B := by
    let f := FinVol.coord L j
    have g : MemLp f 2 (probability (P.energy t)) := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        Orient.Couple.coord_L2 hk hp ((InnerProductSpace.toDual ℝ (InputVec b)).symm f)
    have mean : (∫ z, f z ∂probability (P.energy t)) = 0 := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        centered_mean_zero P ht ((InnerProductSpace.toDual ℝ (InputVec b)).symm f)
    have est (x w) : (fderiv ℝ f x w)^2 ≤ B * Mod.D₂ (P.energy t) x w w := by
      rw [f.fderiv, ← sq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L w) j) 2).trans (dual x w)
    have bl := brascampLieb _ _ hk _ hp f f.contDiff g (fun _ => B) (integrable_const _)
      est (fun _ => nn)
    simp only [mean, sub_zero, integral_const, probReal_univ, one_smul] at bl
    simp only [Real.norm_eq_abs, sq_abs]
    exact ⟨g.integrable_sq, bl⟩
  have total : Budget (probability (P.energy t)) (fun z => ‖L z‖^2) (2*B) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    simpa using Budget.sum (s := univ) (fun j _ => component j)
  exact total.mono (le_of_eq (by unfold B; ring))

end Orient.Vib.Pinned.Net
