import Order.IdealDensity
import Order.IdealGradient
import Order.IdealMidpoint
import Order.IdealGibbs

noncomputable section
open LJ Real MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

variable {d M R k j : ℕ} {a : Params} {U : Correction} {l c C s Z : ℝ}
  {T : Field M ≃L[ℝ] Vec d} {G : Gibbs d}

def wallCoord (a : Params) (T : Field M ≃L[ℝ] Vec d) (i : Vib.Mod.Idx M k) :=
  (Vib.Mod.argument a i).comp T.symm.toContinuousLinearMap

lemma pull_half (T : Field M ≃L[ℝ] Vec d) (x y : Vec d) :
    T.symm (interpolate (1/2) (x,y)) = halfField (T.symm x) (T.symm y) := by
  rw [interpolate,show (1:ℝ)-1/2 = 1/2 by norm_num,map_add,map_smul,map_smul]
  rfl

lemma pull_metric (metric : ∀ u, ‖T u‖^2 = idealMetric R u) (x : Vec d) :
    idealMetric R (T.symm x) = ‖x‖^2 := by rw [← metric,T.apply_symm_apply]

def modelSupport (a : Params) (k : ℕ) (T : Field M ≃L[ℝ] Vec d) :=
  T.symm ⁻¹' {u | clearField a k u}

def modelEnergy (a : Params) (U : Correction) (k : ℕ) (l : ℝ) (R : ℕ) (s J : ℝ)
    (T : Field M ≃L[ℝ] Vec d) (x : Vec d) :=
  fullEnergy a U k l R (T.symm x)-s-log J

theorem model_mid (p : Vib.Mod.Valid a U l c C M)
    (metric : ∀ u, ‖T u‖^2 = idealMetric R u) (k : ℕ) (s : ℝ) :
    ∀ x ∈ modelSupport a k T, ∀ y ∈ modelSupport a k T, let z := interpolate (1/2) (x,y)
      z ∈ modelSupport a k T ∧ fullEnergy a U k l R (T.symm z)-s ≤
        (fullEnergy a U k l R (T.symm x)-s+(fullEnergy a U k l R (T.symm y)-s))/2 -
          curvature c/8*‖x-y‖^2 := by
  intro x hx y hy
  change clearField a k (T.symm x) at hx
  change clearField a k (T.symm y) at hy
  simp only [modelSupport,Set.mem_preimage,Set.mem_ofPred_eq,pull_half]
  refine ⟨(hx.midpoint hy).1,?_⟩
  have mid := full_midpoint p hx hy R
  dsimp only at mid
  rw [← map_sub,pull_metric metric] at mid
  linarith only [mid]

lemma model_strong (p : Vib.Mod.Valid a U l c C M)
    (metric : ∀ u, ‖T u‖^2 = idealMetric R u) {J : ℝ}
    (supp : G.support = modelSupport a k T) (energy : G.K = modelEnergy a U k l R s J T) :
    G.Strong (curvature c/4) := by
  rw [Gibbs.Strong,supp,energy]
  intro x hx y hy
  obtain ⟨m,le⟩ := model_mid p metric k s x hx y hy
  refine ⟨m,?_⟩
  unfold modelEnergy
  linarith only [le]

theorem model_law (p : Vib.Mod.Valid a U l c C M)
    (metric : ∀ u, ‖T u‖^2 = idealMetric R u) (hp : (pinSet R M).Nonempty)
    (unit : (∫⁻ u : Field M, ENNReal.ofReal (fieldDensity a U k l R s Z u)) = 1) :
    ∃ (J : ℝ) (G : Gibbs d), 0 < J ∧ (volume : Measure (Field M)).map T = ENNReal.ofReal J • volume ∧
      G.Z = Z ∧ G.support = modelSupport a k T ∧ G.K = modelEnergy a U k l R s J T ∧
      (∫ x, T.symm x ∂G.P) = 0 := by
  obtain ⟨J,hJ,vol⟩ := volume_factor T
  let S := {u : Field M | clearField a k u}
  let K := fun u : Field M => fullEnergy a U k l R u-s
  let w := fieldDensity a U k l R s Z (M := M)
  have e (u : Field M) : convexEnergy a U k l M u ≠ ⊤ ↔ u ∈ S := clear_iff p.base
  have m := Vib.energy_meas p.margin p.reg.choose_spec k M
  have sm : MeasurableSet S := by
    rw [show S = {u | convexEnergy a U k l M u = ⊤}ᶜ by
      exact Set.ext fun u => (e u).symm]
    exact (measurableSet_eq_fun m measurable_const).compl
  have km : Measurable K := (m.ennreal_toReal.add (pin_meas R M)).sub_const _
  have low : ∃ b, ∀ u ∈ S, b ≤ K u := by
    refine ⟨0-s,fun u _ => sub_le_sub ?_ le_rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
  have on (u) (hu : 0 < w u) : u ∈ S := by
    apply (e _).mp
    intro h
    simp [w,fieldDensity,h] at hu
  have law (u) (hu : u ∈ S) : w u = exp (-K u-Z) := by
    simp only [w,fieldDensity,ite_eq_right ((e _).mpr hu),K,fullEnergy]
    congr 1; ring
  obtain ⟨G,z,g,b,push⟩ := field_gibbs (curvature_pos p.forms.lo) hJ vol
    (fieldDensity_meas p k R s Z) fieldDensity_nn unit sm km low on law (model_mid p metric k s)
  have int : Integrable T.symm G.P :=
    T.symm.toContinuousLinearMap.integrable_comp (G.lp.integrable one_le_two)
  have im := (integrable_map_measure measurable_id.aestronglyMeasurable
    T.symm.continuous.measurable.aemeasurable).mpr int
  rw [push] at im
  refine ⟨J,G,hJ,vol,z,g,b,?_⟩
  rw [← integral_map T.symm.continuous.measurable.aemeasurable
    (f := fun x => x) measurable_id.aestronglyMeasurable,push]
  exact density_center p hp im

end Orient.Swap.Str
