import Orient.Vib.Mod.Line

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

theorem rank_polynomial {ι : Type} (I : Finset ι) (p : ℝ → ι → ℝ)
    (F : ℝ → Finset ι → ℝ) :
    ∃ (S : Finset ℕ) (a : ℕ → ℝ → ℝ), ∀ t u : ℝ,
      average I (fun i => u*p t i) (F t) = ∑ i ∈ S, a i t * u^i := by
  refine ⟨range (I.card + 1), ?_⟩
  induction I using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨fun _ t => F t ∅, by simp [average_empty]⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha⟩ := ih F
    obtain ⟨b, hb⟩ := ih (fun t S => F t (insert i S))
    -- Keep the old polynomial and shift the insertion difference up by one degree.
    let A (n : ℕ) (t : ℝ) := if n < I.card + 1 then a n t else 0
    let B (n : ℕ) (t : ℝ) := if n = 0 then 0 else p t i * (b (n-1) t - a (n-1) t)
    refine ⟨fun n t => A n t + B n t, fun t u => ?_⟩
    have keep : ∑ n ∈ range (I.card + 1 + 1), A n t * u^n =
        ∑ n ∈ range (I.card + 1), a n t * u^n := by
      rw [sum_range_succ]
      simp only [A, lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
      exact sum_congr rfl fun n hn => by rw [ite_eq_left (mem_range.mp hn)]
    have shift : ∑ n ∈ range (I.card + 1 + 1), B n t * u^n =
        u*p t i * ((∑ n ∈ range (I.card + 1), b n t * u^n) -
          ∑ n ∈ range (I.card + 1), a n t * u^n) := by
      rw [sum_range_succ', ← sum_sub_distrib, mul_sum]
      simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, add_zero]
      refine sum_congr rfl fun n _ => ?_
      rw [pow_succ]
      ring
    rw [average_insert hi, ha t u, hb t u, card_insert_of_notMem hi]
    simp only [add_mul, sum_add_distrib, keep, shift]
    ring

end Orient.Vib.Mod
