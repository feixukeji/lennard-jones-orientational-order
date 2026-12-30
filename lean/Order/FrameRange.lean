import Order.WeightedFrame

noncomputable section
open LJ LJ.Local Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

def Net.toFrames {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    (G : Net b p y l q) (a : G.Angles) : Frames b := fun i => rotP (a (G.ext.map i))

theorem frame_range :
    ∃ M > 0, ∀ w : Window, ∀ᶠ a in table w,
      ∀ {b : Record} {p : Period} {y : b.Space} {l : ℝ} (G : Net b p y l a.analytic),
      0 < l → b.K.Nonempty → b.K = univ.image (fun i => p.wrap (b.pin i)) →
      let D := deviation p l a.analytic (b.placed p y)
      ∃ θ : G.Angles, spokeError G.fans θ ≤ M*D ∧
        (∑ s, (1+G.edgeDepth s)^2 * G.fans.rotation θ s ^ 2) ≤ M*D ∧
        ∀ s, 2 ≤ G.width s → G.fans.rotation θ s ^ 2 * (G.width s:ℝ)^4 ≤ M*G.nearby s := by
  obtain ⟨C,hc,rig⟩ := Rec.Fibre.Mesh.square_rigidity Orient.rigidity
  let A := 64*kernelCost*fitCost C
  let M := max (frameCost C) (max (2049^2 * spinCost C) A)
  have f : frameCost C ≤ M := le_max_left ..
  have e : 2049^2 * spinCost C ≤ M := (le_max_left ..).trans (le_max_right ..)
  have i : A ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨M,(frameCost_pos hc).trans_le f,fun w => ?_⟩
  let B := kernelCost*fitCost C*625
  have hp := kernelCost_pos
  have hp' : 0 < B := by unfold B fitCost; positivity
  have small : ∀ᶠ a in table w, B*a.analytic^2 ≤ 1 := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 2 < 26) (√B)] with g bound
    refine .of_forall fun _ _ _ => ?_
    change B*(g 2)⁻¹^2 ≤ 1
    have pos := (sqrt_pos.mpr hp').trans bound
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact (Real.sq_sqrt hp'.le).symm.trans_le
      (pow_le_pow_left₀ (sqrt_nonneg _) bound.le 2)
  filter_upwards [small,analytic_range w,chart_range w] with a tol range tc
  intro b p y l G hl pin fixed D
  have dn : 0 ≤ D := sum_nonneg fun _ _ => by split <;> positivity
  obtain ⟨θ,x,y,z⟩ := G.weighted_frame hl range.1 tc pin fixed hc rig tol
  exact ⟨θ,x.trans (mul_le_mul_of_nonneg_right f dn),y.trans (mul_le_mul_of_nonneg_right e dn),
    fun s hs => (z s hs).trans (mul_le_mul_of_nonneg_right i (G.nearby_nn s))⟩

end Orient.Vib.Pinned
