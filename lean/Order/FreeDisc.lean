import Order.DiscGaussian
import Order.HighTrace
import Order.BoxPartition

/-! At high mass the free energy can be bounded to first order using
independent Gaussians truncated at unit radius. The bound is uniform
in the regularization because all walls vanish on this product. -/
noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {a : Params} {U : Correction} {x c C t : ℝ}

lemma Valid.free_disc (p : Valid a U x c C M) (hm : 0 < M) (ht : 4 ≤ t)
    (big : 1000 ≤ a.b*√a.β) (k n : ℕ) :
    log (π/(t+(6*C+8))) ≤ freeLog (regularBase a U k x n (M := M)) t := by
  let d := t+6*C
  have pt : 0 < t := by linarith only [ht]
  have hC := p.forms.hi
  have ge : 4 ≤ d := by unfold d; linarith only [ht,hC]
  have pd : 0 < d := by linarith only [ge]
  let W := regularBase a U k x n (M := M)
  have weight : Weight W := (p.homogeneous k n).toWeight
  have compare (u : Field M) : (∏ i, discWeight d (u i)) ≤ weighted W t u := by
    by_cases h : ∀ i, ‖u i‖ ≤ 1
    · have each (i) : discWeight d (u i) = exp (-d*‖u i‖^2) :=
        ite_eq_left (h i)
      simp_rw [each]
      unfold W
      rw [← exp_sum,← mul_sum,weighted,
        p.forms.regular_eq p.margin p.reg.choose_spec,
        continued,quiet_box big n k u h,add_zero,← exp_add,exp_le_exp]
      change -d*squares u ≤ _
      unfold d
      linarith only [(p.quadratic u).2]
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (show discWeight d (u i) = 0 from ite_eq_right hi.not_ge)]
    exact weight.nn _ _
  have g := Integrable.fintype_prod (μ := fun _ : Sites M => volume)
    (f := fun _ => discWeight d) (fun _ => disc_integrable pd)
  have cap := integral_mono g (weight.integrable pt) compare
  rw [integral_fintype_prod_eq_prod,prod_const,card_univ] at cap
  have lower : (π/(d+8))^(Fintype.card (Sites M)) ≤ partition W t :=
    (pow_le_pow_left₀ (by positivity) (disc_gaussian ge) _).trans cap
  have bound := log_le_log (by positivity) lower
  rw [log_pow,count_sites,sites,mul_comm] at bound
  rw [freeLog,le_div_iff₀ (by positivity),← add_assoc]
  exact bound

theorem Valid.mass_trace (p : Valid a U x c C M) (hm : 0 < M) (ht : 4 ≤ t)
    (big : 1000 ≤ a.b*√a.β) (k n : ℕ) :
    1/t - trace (regularBase a U k x n (M := M)) t ≤ (6*C+9)/(t*√t) := by
  have := p.forms.hi
  refine (trace_lower (p.homogeneous k n).toWeight hm (by linarith only [ht] : 0 < t)
    (by positivity : 0 ≤ 6*C+8) (p.free_disc hm ht big k n)).trans_eq ?_
  ring

end Orient.Vib.Mod
