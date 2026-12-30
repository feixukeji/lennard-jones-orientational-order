import Order.SpacingCost

noncomputable section
open LJ Real Filter
namespace Orient.Vib.Mod
open Concrete FinVol

theorem change_force (w : Window) :
    ∀ᶠ a in table w, ∀ U W L H, Regular a.η L U → Regular a.η H W →
      ∀ δ, 0 ≤ δ → PlaneNorm a.η (U-W) δ → ∀ x ∈ interval a.w, ∀ {M : ℕ},
      (∀ u, ContDiffAt ℝ 2 (costAt a U M) (x,u)) →
      (∀ u, ContDiffAt ℝ 2 (costAt a W M) (x,u)) →
      ∀ (u v : Field M) (ε t : ℝ), 0 < ε → δ < t →
        |fderiv ℝ (costAt a U M) (x,u) (0,v) - fderiv ℝ (costAt a W M) (x,u) (0,v)| ≤
          (a.geometryBound^2/ε)*t^2*massScale u + ε*edges v := by
  filter_upwards [change_field w, geometry_large w 1, domains w] with a field large dom
  intro U W L H regU regW δ hd norm x hx M su sw u v ε t he ht
  let F (y : Field M) := smoothEnergy a U x y - smoothEnergy a W x y
  have m := dom.margin x hx
  have sm : ContDiffAt ℝ 2 F u :=
    (((smooth_energy m regU M).sub (smooth_energy m regW M)).of_le (by norm_num)).contDiffAt
  -- The offset is constant along the field direction.
  have diff : fderiv ℝ (costAt a U M) (x,u) (0,v) - fderiv ℝ (costAt a W M) (x,u) (0,v) =
      fderiv ℝ F u v := by
    have left := (Line.along (su u) (0,v)).sub (Line.along (sw u) (0,v))
    have right := (Line.along sm v).first.sub_const (offset a U M x - offset a W M x)
    refine left.first.unique (right.congr_of_eventuallyEq (.of_forall fun s => ?_))
    simp only [costAt, F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero]
    rw [sub_sub_sub_comm]
  have hg := zero_lt_one.trans_le large
  have ht₀ := hd.trans_lt ht
  let r := a.geometryBound * t / ε
  have hr : 0 < r := div_pos (mul_pos hg ht₀) he
  have force := (field.2 U W L H regU regW δ hd norm x hx u (r⁻¹ • v)).2
  have bound := force.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le hg.le)
    (add_nonneg (edges_nn u) (edges_nn (r⁻¹ • v))))
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr,
    edges_smul] at bound
  rw [diff]
  refine bound.trans ?_
  calc
    _ = (a.geometryBound^2/ε)*t^2*edges u + ε*edges v := by
      unfold r
      field_simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (show edges u ≤ massScale u from le_add_of_nonneg_left (sq_nonneg _)) (by positivity)) le_rfl

end Orient.Vib.Mod
