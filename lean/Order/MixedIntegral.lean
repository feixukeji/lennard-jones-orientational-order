import Orient.Thin.Mixed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Order.MixedIntegralWords

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo
open Thin

theorem mixed_integral {k : ℕ} {s : Set (Args k)} (hs : IsOpen s)
    {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : α → SectorFn k) (M : ℝ) (nn : 0 ≤ M)
    (m : ∀ y ∈ s, ∀ A, Measurable (fun a => F a y A))
    (h : ∀ a, SmoothOn 7 s (F a))
    (d : ∀ a y, y ∈ s → ∀ A, ∀ i : ℕ, i ≤ 7 →
      ‖iteratedFDeriv ℝ i (fun z => F a z A) y‖ ≤ M) :
    SmoothOn 7 s (fun y A => ∫ a, F a y A ∂μ) ∧
    (∀ y ∈ s, ∀ A, ∀ i : ℕ, i ≤ 7 →
      ‖iteratedFDeriv ℝ i (fun z => ∫ a, F a z A ∂μ) y‖ ≤
        (1+(k:ℝ)*2)^7 * (M * μ.real univ)) ∧
    (∀ l : List (Op k), l.length ≤ 7 → ∀ y ∈ s, ∀ A,
      Measurable (fun a => mixed l (F a) y A) ∧
      Integrable (fun a => mixed l (F a) y A) μ ∧
      mixed l (fun z B => ∫ a, F a z B ∂μ) y A = ∫ a, mixed l (F a) y A ∂μ) := by
  let g : SectorFn k := fun y A => ∫ a, F a y A ∂μ
  have base (A) : MixedIntegral.Family μ s M 7 (fun a y => F a y A) (fun y => g y A) := by
    refine ⟨fun y hy => m y hy A, fun a y hy => ?_, fun _ _ => rfl⟩
    exact SectorPartials.of_bound ((h a A).contDiffAt (hs.mem_nhds hy)) (d a y hy A)
  have pure (A) := SectorPartials.to_bound hs (mul_nonneg nn measureReal_nonneg)
    (fun _ hy => (base A).integral_data hs hy)
  refine ⟨fun A => (pure A).1, fun y hy A => (pure A).2 y hy, ?_⟩
  intro l hl y hy A
  obtain ⟨_, w⟩ := MixedIntegral.words hs base l (n := 7-l.length) (by omega) A
  exact ⟨w.meas y hy, w.integrable hy, w.eq y hy⟩

end Orient.Evo
