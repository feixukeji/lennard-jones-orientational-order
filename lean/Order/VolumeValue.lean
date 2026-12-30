import Order.RowPartition
import Order.BoxPartition

/-! Uniform absolute pressure on the complete torus. -/
noncomputable section
open LJ Finset Real Filter
namespace Orient.Vib.Mod
open Concrete FinVol

theorem model_value (w : Window) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → a.normBudget ≤ 1 → ∀ x ∈ FinVol.interval a.w, ∀ M ≥ 4, ∀ k n,
        |(model a M U k n x).value| ≤ K * sites M := by
  obtain ⟨c,C,hc,hC,f⟩ := complete_forms w
  let B := (6*C+1)+rowCost c
  let T := siteCost (radius w)*(16/15)
  have r : 0 ≤ rowCost c := by unfold rowCost; positivity
  have sc : 0 ≤ siteCost (radius w) := by unfold siteCost; positivity
  have t : 0 ≤ T := mul_nonneg sc (by norm_num)
  have b : 0 < B := by unfold B; positivity
  refine ⟨B+T,by positivity,?_⟩
  have radiusEq : ∀ᶠ a in table w, listRadius a = radius w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [f,warm_box w,radiusEq] with a forms big rad
  intro U L reg norm hd h₁ x hx M hm k n
  have p := forms _ _ reg norm x hx M hm
  have m : 0 < M := by omega
  have mass : 0 < startMass M := by unfold startMass; positivity
  have s : 0 ≤ sites M := sq_nonneg _
  have z := (p.homogeneous k n).pos mass
  have lower := p.lower_partition m big k n
  have upper := p.upper_partition m k n
  have abslog : |log (partition (regularBase a U k x n (M := M)) (startMass M))| ≤ B*sites M := by
    apply abs_le.mpr
    unfold B
    constructor <;> linarith [mul_nonneg r s,mul_nonneg hC.le s]
  have cost : |site a U x| ≤ T := by
    have est := (terms_sum (show 0 ≤ listRadius a by rw [rad]; exact (radius_pos w).le) norm hd
      (by linarith [p.margin.eta,p.margin.gap] : a.η < x)).2
    rw [rad] at est
    unfold T
    exact est.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right sc h₁) (by norm_num))
  rw [Ensemble.value,(p.model_eq m k n).2.1,log_mul z.ne' (exp_pos _).ne',log_exp,offset]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg s,add_mul,mul_comm T]
  exact add_le_add abslog (mul_le_mul_of_nonneg_left cost s)

end Orient.Vib.Mod
