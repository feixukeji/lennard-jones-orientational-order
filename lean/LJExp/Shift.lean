import LJExp.Lower
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Translates of Gibbs states

The translate of a Gibbs state is a Gibbs state with the same parameters.  Hence bounds near the
origin which are uniform in the Gibbs state hold near every point.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ} {P : Measure Config}

/-- Translation as a measurable equivalence. -/
noncomputable def shiftEquiv (z : Plane) : Config ≃ᵐ Config where
  toFun := Config.shift z
  invFun := Config.shift (-z)
  left_inv S := by rw [Config.shift_shift, add_neg_cancel, Config.shift_zero]
  right_inv S := by rw [Config.shift_shift, neg_add_cancel, Config.shift_zero]
  measurable_toFun := Config.measurable_shift' z
  measurable_invFun := Config.measurable_shift' (-z)

lemma shiftEquiv_apply (z : Plane) (S : Config) : shiftEquiv z S = S.shift z := rfl

lemma add_mem_square {x z w : Plane} {s : ℝ} :
    x + z ∈ Local.square w s ↔ x ∈ Local.square (w - z) s := by
  refine forall_congr' fun i => ?_
  have e1 : (x + z) i = x i + z i := rfl
  have e2 : (w - z) i = w i - z i := rfl
  rw [e1, e2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma shift_out (S : Config) (z w : Plane) (s : ℝ) :
    (S.shift z).out (Local.square w s) = (S.out (Local.square (w - z) s)).shift z := by
  apply Config.ext'
  change (fun x => x + z) '' S.1 \ Local.square w s =
    (fun x => x + z) '' (S.1 \ Local.square (w - z) s)
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, fun h' => h (add_mem_square.mpr h')⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun h' => h (add_mem_square.mp h')⟩

lemma shift_add (ξ : Config) (z : Plane) {N : ℕ} (x : Fin N → Plane) :
    (ξ.shift z).add (fun i => x i + z) = (ξ.add x).shift z := by
  apply Config.ext'
  change range (fun i => x i + z) ∪ (fun x => x + z) '' ξ.1 = (fun x => x + z) '' (range x ∪ ξ.1)
  rw [image_union, ← range_comp]
  rfl

lemma energy_shift (z : Plane) {N : ℕ} (x : Fin N → Plane) :
    Gen.energy m n (fun i => x i + z) = Gen.energy m n x := by
  unfold Gen.energy
  simp only [dist_add_right]

lemma gWeight_shift (ξ : Config) (z : Plane) {N : ℕ} (x : Fin N → Plane) :
    gWeight m n β μ (ξ.shift z) (fun i => x i + z) = gWeight m n β μ ξ x := by
  classical
  set e : ξ.1 ≃ (ξ.shift z).1 := Equiv.Set.image (fun x => x + z) ξ.1 (add_left_injective z) with he
  have hcomp : ∀ a : Plane, (fun y : (ξ.shift z).1 => Gen.V m n (dist (a + z) y.1)) ∘ e =
      fun y : ξ.1 => Gen.V m n (dist a y.1) := by
    intro a; funext y
    change Gen.V m n (dist (a + z) (y.1 + z)) = _
    rw [dist_add_right]
  have hs : ∀ a : Plane, (Summable fun y : (ξ.shift z).1 => Gen.V m n (dist (a + z) y.1)) ↔
      Summable fun y : ξ.1 => Gen.V m n (dist a y.1) := fun a => by
    rw [← hcomp a, e.summable_iff]
  have ht : ∀ a : Plane, ∑' y : (ξ.shift z).1, Gen.V m n (dist (a + z) y.1) =
      ∑' y : ξ.1, Gen.V m n (dist a y.1) := fun a => by
    rw [← e.tsum_eq]
    exact tsum_congr fun y => congrFun (hcomp a) y
  unfold gWeight
  simp only [hs, ht, energy_shift]

lemma poissonInt_shift (z w : Plane) (s : ℝ) (F : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞) :
    poissonInt (Local.square w s) F =
      poissonInt (Local.square (w - z) s) fun N x => F N fun i => x i + z := by
  have hv : volume (Local.square w s) = volume (Local.square (w - z) s) := by
    have e : Local.square (w - z) s = (fun x => x + z) ⁻¹' Local.square w s := by
      ext x; exact add_mem_square.symm
    rw [e, measure_preimage_add_right]
  unfold poissonInt
  rw [hv]
  congr 1
  refine tsum_congr fun N => ?_
  congr 1
  have hp := measurePreserving_add_right (volume : Measure (Fin N → Plane)) fun _ => z
  have h := hp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight fun _ : Fin N => z).measurableEmbedding
    (F N) (univ.pi fun _ => Local.square w s)
  rw [← h]
  have e : (fun x : Fin N → Plane => x + fun _ => z) ⁻¹' (univ.pi fun _ => Local.square w s) =
      univ.pi fun _ => Local.square (w - z) s := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Pi.add_apply]
    exact forall_congr' fun i => add_mem_square
  rw [e]
  rfl

lemma partG_shift (z w : Plane) (s : ℝ) (ξ : Config) :
    partG m n β μ (Local.square w s) (ξ.shift z) = partG m n β μ (Local.square (w - z) s) ξ := by
  unfold partG
  rw [poissonInt_shift z]
  simp only [gWeight_shift]

/-- Translates of Gibbs states are Gibbs states. -/
theorem IsGibbs.shift (hP : IsGibbs m n β μ P) (z : Plane) :
    IsGibbs m n β μ (P.map (Config.shift z)) := by
  haveI := hP.prob
  have hms := Config.measurable_shift' z
  refine ⟨⟨by rw [Measure.map_apply hms MeasurableSet.univ, preimage_univ, measure_univ]⟩, fun w s hs => ?_, fun w s hs f hf => ?_⟩
  · have h := hP.fin (w - z) s hs
    refine ((shiftEquiv z).measurableEmbedding.ae_map_iff (μ := P)).mpr ?_
    filter_upwards [h] with S hS
    rw [shiftEquiv_apply, shift_out, partG_shift]
    exact hS
  · have e : ∀ g : Config → ℝ≥0∞, ∫⁻ S, g S ∂P.map (Config.shift z) = ∫⁻ S, g (S.shift z) ∂P :=
      fun g => lintegral_map_equiv g (shiftEquiv z)
    rw [e, e, hP.dlr (w - z) s hs (fun S => f (S.shift z)) (hf.comp hms)]
    refine lintegral_congr fun S => ?_
    rw [shift_out, partG_shift, poissonInt_shift z w]
    simp only [gWeight_shift, shift_add]

end LJ.Exp
