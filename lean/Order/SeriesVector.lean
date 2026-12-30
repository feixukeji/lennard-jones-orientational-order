import Order.GraphDrive
import Order.ForceSeries

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Pinned
open Cpl

theorem vector_series :
    ∃ C > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {K r : ℝ} {d : ℕ},
      0 ≤ K → 0 < r → ∀ (I : Finset ℕ), (∀ k ∈ I, r ≤ (2:ℝ)^k) →
      ∀ G : ℕ → Ω → ℝ,
        (∀ k ∈ I, Budget P (G k) (K*((k:ℝ)+1)^2*(1/50:ℝ)^k)) →
        ∃ g, Budget P g (C*K/(r^5*√r)) ∧ ∀ z : Ω, ∀ f : ℕ → Fin d → ℝ,
          (∀ k ∈ I, normSq (f k) ≤ G k z) →
          normSq (fun i => ∑ k ∈ I, f k i) ≤ g z := by
  obtain ⟨C,hC,series⟩ := Mod.series_budget
  refine ⟨C,hC,?_⟩
  intro Ω _ P K r d hk hr I size G pay
  obtain ⟨g,budget,bound⟩ := series hk hr I size G pay
  refine ⟨g,budget,?_⟩
  intro z f hf
  let v (k : ℕ) : Vec d := WithLp.toLp 2 (f k)
  have sq (x : Vec d) : ‖x‖^2 = normSq (fun i => x i) := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,normSq]
  have coord (i : Fin d) : (∑ k ∈ I, v k) i = ∑ k ∈ I, f k i :=
    map_sum (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ) v I
  have total := bound z (fun k => ‖v k‖) (fun k h => (sq (v k)).trans_le (hf k h))
  simpa only [sq,coord] using (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I v) 2).trans total

end Orient.Vib.Pinned
