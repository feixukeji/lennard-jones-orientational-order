import Order.SpacingCost

noncomputable section
open LJ Real
namespace Orient.Vib.Mod
open Concrete FinVol

variable {a : Params} {M : ℕ} {x y c C : ℝ} {U W : Correction}

theorem model_lower (p : Valid a U x c C M) (hm : 0 < M) (k n : ℕ) (z w : Vec (dim M)) :
    let K := (model a M U k n x).K
    K z + fderiv ℝ K z (w-z) + c*edges ((pack M).symm w - (pack M).symm z)/2 ≤ K w := by
  intro K
  have ht : 0 < startMass M := by unfold startMass; positivity
  have bound (u : Vec (dim M)) : c*edges ((pack M).symm (w-z)) ≤ D₂ K u (w-z) (w-z) := by
    unfold K
    rw [(p.model_eq hm k n).1.1]
    exact (le_add_of_nonneg_right (by positivity)).trans
      (p.lower k n (startMass M) (offset a U M x) u (w-z))
  have h := support_lower (model a M U k n x).smooth.1 z (w-z) bound
  rwa [add_sub_cancel, map_sub (pack M).symm] at h

theorem model_force (p : Valid a U x c C M) (q : Valid a W y c C M) (hm : 0 < M)
    (sx : ∀ u, ContDiffAt ℝ 2 (costAt a U M) (x,u))
    (sy : ∀ u, ContDiffAt ℝ 2 (costAt a W M) (y,u))
    (k n : ℕ) (z w : Vec (dim M)) :
    let u := (pack M).symm z
    let v := (pack M).symm w
    fderiv ℝ (model a M U k n x).K z w - fderiv ℝ (model a M W k n y).K z w =
      fderiv ℝ (costAt a U M) (x,u) (0,v) - fderiv ℝ (costAt a W M) (y,u) (0,v) := by
  intro u v
  have models := (Line.along (x := z) (model a M U k n x).smooth.1.contDiffAt w).sub
    (Line.along (x := z) (model a M W k n y).smooth.1.contDiffAt w)
  have costs := (Line.along (sx u) (0,v)).sub (Line.along (sy u) (0,v))
  refine models.first.unique (costs.congr (.of_forall fun t => ?_)).first
  simp only [(p.model_eq hm k n).1.1, (q.model_eq hm k n).1.1, potential, continued,
    costAt, u, v, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_zero, add_zero]
  abel

end Orient.Vib.Mod
