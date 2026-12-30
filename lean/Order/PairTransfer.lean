import Order.PairBilinear

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

lemma line_gradient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (x v h : E) {B : ℝ}
    (sm : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 F (x+t • v))
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, |D₂ F (x+t • v) v h| ≤ B) :
    |fderiv ℝ F (x+v) h - fderiv ℝ F x h| ≤ B := by
  let g (t : ℝ) := fderiv ℝ F (x+t • v) h
  let G (t : ℝ) := D₂ F (x+t • v) v h
  have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt g (G t) t := by
    have d := ((sm t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have path := d.hasFDerivAt.comp_hasDerivAt t (Line.affine x v t)
    simpa only [map_zero,add_zero] using! path.clm_apply (hasDerivAt_const t h)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope g G zero_lt_one
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Set.Ioo_subset_Icc_self ht))
  simp only [g,G,one_smul,zero_smul,add_zero,sub_zero,div_one] at eq
  rw [← eq]
  exact bound t (Set.Ioo_subset_Icc_self ht)

theorem pair_transfer (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ R ≥ r, ∀ z u q v : Plane, R ≤ ‖z‖ → R ≤ ‖z+u‖ →
      |fderiv ℝ (pair a (z+u)) q v - fderiv ℝ (pair a z) q v| ≤
        A/R^8 * (‖u‖/R*‖q‖)*‖v‖ := by
  obtain ⟨C,hc,cross⟩ := pair_bilinear w (half_pos hr)
  obtain ⟨B,hb,base⟩ := pair_base w hr
  refine ⟨max (512*C) (4*B),by positivity,?_⟩
  filter_upwards [cross,pair_regular w (half_pos hr),base] with a mixed reg fixed
  intro R hR z u q v hz hu
  have rp := hr.trans_le hR
  have grow {c d : ℝ} (le : c ≤ d) :
      c/R^8*(‖u‖/R*‖q‖)*‖v‖ ≤ d/R^8*(‖u‖/R*‖q‖)*‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right le (by positivity)) (by positivity)) (norm_nonneg _)
  have decay {c d : ℝ} {y : Plane} (cp : 0 < c) (dp : 0 < d) (hy : d ≤ ‖y‖) :
      c/‖y‖^8 ≤ c/d^8 :=
    div_le_div_of_nonneg_left cp.le (pow_pos dp 8) (pow_le_pow_left₀ dp.le hy 8)
  rcases le_or_gt ‖u‖ (R/2) with small|large
  · refine le_trans ?_ (grow (le_max_left _ _))
    have dist (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : R/2 ≤ ‖z+t • u‖ := by
      have step : ‖t • u‖ ≤ R/2 := by
        rw [norm_smul,Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans small
      have tri := norm_sub_le (z+t • u) (t • u)
      rw [add_sub_cancel_right] at tri
      linarith only [tri,step,hz]
    have path (t : ℝ) : (z,q)+t • (u,(0:Plane)) = (z+t • u,q) := by ext1 <;> simp
    have near : r/2 ≤ R/2 := by linarith only [hR]
    have low := (half_le_self hr.le).trans hR
    rw [← pair_gradient a (reg (z+u) (low.trans hu) q) v,
      ← pair_gradient a (reg z (low.trans hz) q) v,
      show (z+u,q) = (z,q)+(u,(0:Plane)) by ext1 <;> simp]
    apply line_gradient
    · intro t ht
      rw [path]
      exact reg _ (near.trans (dist t ht)) q
    intro t ht
    rw [path]
    have len := dist t ht
    have speed := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (norm_nonneg u) (half_pos rp) len) (norm_nonneg q)
    refine (mixed _ (near.trans len) q u v).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul (decay hc (half_pos rp) len) speed (by positivity) (by positivity))
      (norm_nonneg v)).trans_eq ?_)
    rw [div_pow,div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  refine le_trans ?_ (grow (le_max_right _ _))
  have endpoint (y : Plane) (hy : R ≤ ‖y‖) :
      |fderiv ℝ (pair a y) q v| ≤ B/R^8*‖q‖*‖v‖ :=
    ((fixed y (hR.trans hy)).2.2.1 q v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (decay hb rp hy) (norm_nonneg q)) (norm_nonneg v))
  have ratio : 1/2 ≤ ‖u‖/R := (le_div_iff₀ rp).mpr (by linarith only [large])
  refine (abs_sub _ _).trans ((add_le_add (endpoint _ hu) (endpoint _ hz)).trans ?_)
  calc
    _ = B/R^8*‖q‖*‖v‖*2 := by ring
    _ ≤ B/R^8*‖q‖*‖v‖*(4*(‖u‖/R)) :=
      mul_le_mul_of_nonneg_left (by linarith only [ratio]) (by positivity)
    _ = _ := by ring

end Orient.Vib.Mod
