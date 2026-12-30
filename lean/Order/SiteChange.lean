import Order.CorrectionDiff
import Order.SiteDeriv

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem site_sensitivity {η B : ℝ} (he : 0 < η) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : Params} {L H δ D : ℝ} {U W : Correction}, listRadius a = B →
      Regular η L U → Regular η H W → PlaneNorm η U D → PlaneNorm η W D → 0 ≤ D →
      PlaneNorm η (U-W) δ → 0 ≤ δ → ∀ x : ℝ, η < x →
      |site a U x-site a W x| + |deriv (site a U) x-deriv (site a W) x| ≤ C*δ := by
  obtain ⟨C,hc,diff⟩ := site_derivatives he hb
  refine ⟨C,hc,?_⟩
  intro a L H δ D U W eq h g u v hD t hd x hx
  have e : site a (U-W) =ᶠ[𝓝 x] (fun y => site a U y-site a W y) :=
    (lt_mem_nhds hx).mono fun y hy => site_sub u v hD hD (eq.symm ▸ hb) hy
  have de := e.deriv_eq.trans (((diff eq h u hD x hx).1.sub (diff eq g v hD x hx).1).deriv)
  rw [← e.eq_of_nhds,← de]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (diff eq (regular_sub h g) t hd x hx).2.2

end Orient.Vib.Mod
