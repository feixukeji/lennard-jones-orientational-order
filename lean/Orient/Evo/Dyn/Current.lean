import Orient.Evo.Dyn.Normalize

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

lemma instant_finite (pr : r.Propagated j) (hp : r.a.radius j ≤ p.L)
    (z : r.Z j p ≠ ⊤) (ex : ∀ X, 0 ≤ r.exitRate j p X)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : instant r j p 1 t ≠ ⊤ := by
  let b := ENNReal.ofReal (Real.exp (jumpBound r j p))
  have b' : b ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [instant_one]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top b' z) ?_
  rw [Run.Z,← integrate_const_mul _ _ _ _ b']
  apply integrate_mono
  intro X _
  rw [current]
  split
  · rename_i hx
    have t₁ : r.flow j t p X - r.U j p X ≤ jumpBound r j p :=
      ((pr.2.2.2.2 t ht).2.1 p hp X hx).1.2
    rw [ENNReal.ofReal_mul' (Real.exp_pos _).le,mul_comm]
    apply mul_le_mul_of_nonneg_right _ bot_le
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by linarith [mul_nonneg ht.1 (ex X)]))
  exact bot_le

def Conserved (r : Run) (j : ℕ) (p : Period) :=
  ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun u => (instant r j p 1 u).toReal)
    0 (Icc 0 1) t

theorem normalize {a : Params} {U : Correction} (c : a.Cold) (v : a.Valid)
    (s : Schedule (run a U) (j+1) p) (h : (run a U).Input j) (pr : (run a U).Propagated j)
    (d : Conserved (run a U) j p) : Normalized (run a U) j p := by
  have fin := Z_finite s.η s.β h (s.minL _ (Nat.le_succ _)) (s.gates _ (Nat.le_succ _))
    fun i _ => exit_nonneg c v U i p
  exact constant_mass s.η pr
    (fun _ ht => instant_finite pr (s.minL (j+1) le_rfl) fin (exit_nonneg c v U j p) ht) d

end Orient.Evo.Dyn
