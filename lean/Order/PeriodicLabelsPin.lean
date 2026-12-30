import Orient.Swap.Pin
import Orient.Swap.End.Frame
import Orient.Evo.Period

noncomputable section
open LJ LJ.Local LJ.Exp Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str.PeriodicLabels
open Concrete

lemma mass_domain {k : ℕ} {q : Period} {f g : Cloud → ℝ≥0∞}
    (h : ∀ A, (∀ x ∈ A, x.1 ∈ q.domain) → f A ≤ g A) :
    integrate k q.domain f ≤ integrate k q.domain g := by
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [ae_restrict_mem (measurableSet_lb (Fin n) q.domain_measurable)] with x hx
  refine Finset.sum_le_sum fun w _ => h _ ?_
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact mem_lb.mp hx i

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {A : Cloud}

-- A uniform bound on all finite subsums justifies passing the real pin sum
-- through ofReal, including when there is no admissible lift.
lemma pin_sum (c : End.Context a U j p q ν) (ps : PinScale a) (sep : separated q a.η A) :
    let r := run a U
    ENNReal.ofReal (r.pinMass j p ν A) =
      ∑' s : Lifts a j (r.spacing j) p ν A,
        ENNReal.ofReal (exp (-pinEnergy (a.R j) (Run.periodField (a.M j) s.val))) := by
  intro r
  have tor : torus a j (r.spacing j) p ν = q :=
    torus_eq (r := r) (p := p) (ν := ν) c.ref c.angle_eq
  have length : a.η ≤ q.L := by
    rw [show q.L = a.M j*r.spacing j from c.ref]
    have m : 1 ≤ (a.M j:ℝ) := by
      exact_mod_cast (show 1 ≤ a.M j by unfold Params.M; have := c.Rpos; omega)
    exact (show a.η ≤ r.spacing j by linarith only [c.η,c.gap]).trans
      (le_mul_of_one_le_left c.pos.le m)
  obtain ⟨_,K,_,pack,_⟩ := ps
  let d := a.C*(a.R j:ℝ)^(1/8:ℝ)
  let f := fun s : Lifts a j (r.spacing j) p ν A =>
    exp (-pinEnergy (a.R j) (Run.periodField (a.M j) s.val))
  have nn : 0 ≤ f := fun _ => (exp_pos _).le
  change ENNReal.ofReal (∑' s, f s) = ∑' s, ENNReal.ofReal (f s)
  refine ENNReal.ofReal_tsum_of_nonneg nn (summable_of_sum_le (c := K*(1+d^2)^2) nn ?_)
  intro S
  have spaced : Local.Sep a.η (fun s : Lifts a j (r.spacing j) p ν A =>
      disp s (corner (a.R j))) S :=
    fun s _ t _ => corner_sep c.cold.1 c.η c.Rpos (tor.symm ▸ length) (tor.symm ▸ sep) s t
  have card := pack S _ spaced 0 d
    (mul_nonneg c.cold.2.1.le (Real.rpow_nonneg (by positivity) _))
    (fun s _ => by rw [sub_zero]; exact disp_le s c.cold.1 c.Rpos)
  refine le_trans (b := (S.card:ℝ)) ?_ card
  simpa using Finset.sum_le_card_nsmul S f 1 (fun s _ =>
    exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold pinEnergy; positivity)))

end Orient.Swap.Str.PeriodicLabels
