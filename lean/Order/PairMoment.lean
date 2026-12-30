import Order.PairAngle

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C t : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma pair_moment (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (s : G.Sites) {v : Lattice} (hv : v ≠ 0) :
    Budget (probability (P.energy t)) (G.pairSize θ s v)
      ((8+4040*pointConstant)/c * G.pairCharge θ s v) := by
  have natural : Budget (probability (P.energy t))
      (fun z => (G.pairFactor θ s v * ‖G.naturalRead s z v‖)^2)
      (8/c * G.pairCharge θ s v) := by
    have rel := relative_budget bound hc hC P ht s v
    by_cases deep : G.pairDeep s v
    · have pos : 0 < ‖pt v‖ := zero_lt_one.trans_le (Mod.tri_le hv 1)
      simp only [pairFactor, pairCharge, ite_eq_left deep, mul_pow]
      refine (rel.mul (sq_nonneg (‖G.chartError θ s v‖ / ‖pt v‖))).mono ?_
      rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ pos.ne']
      exact mul_le_mul_of_nonneg_left (G.patch_offset θ s le_rfl) (by positivity)
    simp only [pairFactor, pairCharge, ite_eq_right deep, one_mul]
    by_cases touch : G.touches s v
    · rw [ite_eq_left touch]
      exact rel
    have inactive (z : InputVec b) := (G.pair_inactive θ s v touch z).1
    simp [Budget, touch, inactive]
  let L := G.tiltMap θ s v
  let B := 2020*pointConstant * G.pairCharge θ s v / c
  have nn : 0 ≤ B := div_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) pointConstant_pos.le) (G.pairCharge_nn ..)) hc.le
  have dual (x w : InputVec b) : ‖L w‖^2 ≤ B * Mod.D₂ (P.energy t) x w w := by
    have lower := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖w‖^2)).trans
      (lattice_lower bound hc hC P ht x w)
    rw [show L w = G.shiftRead θ s w v from G.tiltMap_apply θ s v w]
    refine (G.pair_angle hl low hq tc buf ok card pin fixed θ s hv false w).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lower nn))
    rw [← mul_assoc B, div_mul_cancel₀ _ hc.ne']
    rfl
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
  have tilt : Budget (probability (P.energy t)) (fun z => ‖L z‖^2) (2*B) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    simpa using Budget.sum (s := univ) (fun j _ => component j)
  simp only [L, G.tiltMap_apply] at tilt
  exact (natural.add tilt).mono (le_of_eq (by unfold B; ring))

end Orient.Vib.Pinned.Net
