import Order.MotionPressure
import Orient.Rigid.ComplexPlane

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete Rigid

lemma pair_similarity (a : Params) (z q : Plane) {w : ℂ} (hw : w ≠ 0) :
    pair a (Z.symm (w*Z z)) q =
      pair a (‖w‖ • z) (‖w‖ • Z.symm (Z q/w)) := by
  let u := Z.symm (Z q/w)
  have scale (v : Plane) : ‖Z.symm (w*Z v)‖ = ‖‖w‖ • v‖ := by
    rw [Z.symm.norm_map, norm_mul, Z.norm_map, norm_smul, Real.norm_of_nonneg (norm_nonneg w)]
  have back : Z.symm (w*Z u) = q := by
    unfold u
    rw [Z.apply_symm_apply, mul_div_cancel₀ _ hw, Z.symm_apply_apply]
  have length : ‖‖w‖ • u‖ = ‖q‖ := by rw [← scale, back]
  have path (t : ℝ) : ‖‖w‖ • z + t • ‖w‖ • u‖ = ‖Z.symm (w*Z z) + t • q‖ := by
    rw [smul_comm t ‖w‖, ← smul_add, ← scale, map_add, map_smul, mul_add,
      mul_smul_comm, map_add, map_smul, back]
  change pair a (Z.symm (w*Z z)) q = pair a (‖w‖ • z) (‖w‖ • u)
  simp only [pair, path, scale z, length]

lemma pair_split (w : Window) :
    ∃ x ∈ FinVol.interval w, ∃ y ∈ FinVol.interval w, ∃ g h : ℝ → ℝ,
      ContDiffOn ℝ 2 g (Set.Ioi 0) ∧ ContDiffOn ℝ 2 h (Set.Ioi 0) ∧
      ∀ (a : Params), a.w = w → ∀ {z : Plane}, z ≠ 0 → ∀ p q : Plane, p ≠ 0 →
      let r := Z p / Z z
      pair a p q = g ‖r‖ * pair a (x • z) (x • Z.symm (Z q/r)) +
        h ‖r‖ * pair a (y • z) (y • Z.symm (Z q/r)) := by
  obtain ⟨x,hx,y,hy,g,h,hg,hh,interp⟩ := power_interpolation w
  refine ⟨x,hx,y,hy,g,h,hg,hh,?_⟩
  rintro a rfl z hz p q hp r
  have nz : Z z ≠ 0 := by rwa [← norm_pos_iff, Z.norm_map, norm_pos_iff]
  have np : Z p ≠ 0 := by rwa [← norm_pos_iff, Z.norm_map, norm_pos_iff]
  have hr : r ≠ 0 := div_ne_zero np nz
  have eq := pair_similarity a z q hr
  rw [show r * Z z = Z p from div_mul_cancel₀ _ nz, Z.symm_apply_apply] at eq
  exact eq.trans (interp _ (pair_powers a hz (Z.symm (Z q/r))) ‖r‖ (norm_pos_iff.mpr hr))

end Orient.Vib.Mod
