import Orient.Vib.Mod.Line

/-! Integrating derivatives of an average in the rank parameter. -/
noncomputable section
open LJ MeasureTheory Set Filter Topology
open scoped Classical
namespace Orient.Vib.Mod

private lemma restore_integral {w : ℝ → ℝ} (hw : Continuous w) (q : ℝ) (f : ℝ → ℝ)
    (hf : IntegrableOn (fun p => f p - w p * f q) (Icc 0 1)) :
    IntegrableOn f (Icc 0 1) ∧
      (∫ p in Icc (0:ℝ) 1, f p) =
        (∫ p in Icc (0:ℝ) 1, f p - w p * f q) + (∫ p in Icc (0:ℝ) 1, w p) * f q := by
  have iw : IntegrableOn (fun p => w p * f q) (Icc 0 1) := (hw.mul_const _).integrableOn_Icc
  constructor
  · simpa only [Pi.add_def, sub_add_cancel] using hf.add iw
  rw [← integral_mul_const, ← integral_add hf iw]
  simp only [sub_add_cancel]

-- Eliminate one continuous factor at a time by subtracting a multiple of
-- a point evaluation. No regularity of the individual coefficients is needed.
private lemma line_integral_sum (I : Finset ℕ) (a g : ℕ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) (d e : ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (pol : ∀ t p, F t p = ∑ i ∈ I, g i p * a i t)
    (h : ∀ p, Line (fun t => F t p) (d p) (e p)) :
    (∀ t, IntegrableOn (F t) (Icc 0 1)) ∧
    IntegrableOn d (Icc 0 1) ∧ IntegrableOn e (Icc 0 1) ∧
    Line (fun t => ∫ p in Icc (0:ℝ) 1, F t p)
      (∫ p in Icc (0:ℝ) 1, d p) (∫ p in Icc (0:ℝ) 1, e p) := by
  induction I using Finset.induction_on generalizing g F d e with
  | empty =>
    have zero : F = fun _ _ => 0 := by
      funext t p
      simpa only [Finset.sum_empty] using pol t p
    subst F
    have hd : d = fun _ => 0 := funext fun p => (h p).first.unique (Line.const 0).first
    have he : e = fun _ => 0 := funext fun p => (h p).second.unique (Line.const 0).second
    subst d e
    refine ⟨fun _ => integrableOn_zero, integrableOn_zero, integrableOn_zero, ?_⟩
    simp only [integral_zero]
    exact Line.const 0
  | @insert i I hi ih =>
    obtain ⟨q, w, hw, pivot⟩ : ∃ (q : ℝ) (w : ℝ → ℝ), Continuous w ∧
        ∀ p, g i p = w p * g i q := by
      by_cases z : ∀ p, g i p = 0
      · exact ⟨0, fun _ => 0, continuous_const, fun p => by rw [z p, zero_mul]⟩
      obtain ⟨q, hq⟩ := not_forall.mp z
      exact ⟨q, fun p => g i p / g i q, (hg i).div_const _, fun p => (div_mul_cancel₀ _ hq).symm⟩
    let G (t p : ℝ) := F t p - w p * F t q
    let g' (j : ℕ) (p : ℝ) := g j p - w p * g j q
    let d' (p : ℝ) := d p - w p * d q
    let e' (p : ℝ) := e p - w p * e q
    have rep (t p) : G t p = ∑ j ∈ I, g' j p * a j t := by
      unfold G g'
      rw [pol t p, pol t q, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi,
        pivot p]
      simp only [← mul_assoc, ← sub_mul, sub_self, zero_add]
    have line (p) : Line (fun t => G t p) (d' p) (e' p) :=
      (h p).sub ((h q).scale (w p))
    obtain ⟨iG, id', ie', L⟩ := ih g' G d' e'
      (fun j => (hg j).sub (hw.mul_const _)) rep line
    have hf (t) := restore_integral hw q (F t) (iG t)
    obtain ⟨id, rd⟩ := restore_integral hw q d id'
    obtain ⟨ie, re⟩ := restore_integral hw q e ie'
    refine ⟨fun t => (hf t).1, id, ie, ?_⟩
    rw [rd, re]
    apply (L.add ((h q).scale (∫ p in Icc (0:ℝ) 1, w p))).congr
    exact .of_forall fun t => (hf t).2

theorem line_integral (F : ℝ → ℝ → ℝ) (d e : ℝ → ℝ)
    (pol : ∃ (I : Finset ℕ) (a : ℕ → ℝ → ℝ), ∀ t p, F t p = ∑ i ∈ I, a i t * p^i)
    (h : ∀ p, Line (fun t => F t p) (d p) (e p)) :
    IntegrableOn d (Icc 0 1) ∧ IntegrableOn e (Icc 0 1) ∧
    Line (fun t => ∫ p in Icc (0:ℝ) 1, F t p)
      (∫ p in Icc (0:ℝ) 1, d p) (∫ p in Icc (0:ℝ) 1, e p) := by
  obtain ⟨I, a, rep⟩ := pol
  refine (line_integral_sum I a (fun i p => p^i) F d e (fun i => continuous_id.pow i) ?_ h).2
  intro t p
  rw [rep]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Orient.Vib.Mod
