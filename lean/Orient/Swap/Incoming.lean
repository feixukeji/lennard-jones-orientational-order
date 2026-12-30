import Orient.Swap.Base
import Orient.Swap.LogTail

/-! §8.1. Summation over all output labels. The polynomial estimate
on the coefficients is separate from integration and the ratio gain. -/
noncomputable section
open LJ Set MeasureTheory Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

abbrev Word := List (Plane × Fin 2)

def relative (r : Run) (j : ℕ) (p : Period) (z : Plane) (t : ℝ)
    (C D : Cloud) (f : Patch) (m : ℕ) (P Q : ℝ) (ops : Word) :=
  ∀ A, let F := density r j p z t C D f [] A
       density r j p z t C D f ops A ≤ Q*(1+max 0 (P - Real.log F))^m*F

def feeAt (r : Run) (j : ℕ) (p : Period) (ν : Channel) (D : Cloud)
    (m : ℕ) (P Q : ℝ) :=
  if 0 < r.refill j p ν D then
    logCost Q P (logVolume (r.a.topBit j+1) (r.polygon j p ν)) (gain r.a j) m
      (output r j p ν D)
  else 0

def JetEstimates (r : Run) (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ z ∈ p.domain, ∀ X, r.sectorOK j p X →
    ∃ (m : ℕ) (P Q : ℝ), 0 ≤ Q ∧
      (∀ D ∈ X.powerset, ∀ f : r.labels j (X \ D),
        exit_control r j p (z,X \ D,f.val) D ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ ops : Word, ops.length ≤ 7 →
          (∀ op ∈ ops, ∃ a ∈ X, a.1 = op.1) →
          relative r j p z t (X \ D) D f m P Q ops) ∧
      ∑ D ∈ X.powerset, (∑' f : r.labels j (X \ D), ENNReal.ofReal
        (feeAt r j p (z,X \ D,f.val) D m P Q)) ≤ ENNReal.ofReal (r.a.polynomial j)

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane} {t P Q : ℝ}
  {C D : Cloud} {ops : Word} {m : ℕ}

lemma single_channel (v : a.Valid) (c : a.Cold) (four : (run a U).Four j)
    (ratio : (run a U).Ratio j) (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : (run a U).sectorOK j p C)
    (hd : (run a U).sectorOK j p D) (f : (run a U).labels j C)
    (rate : exit_control (run a U) j p (z,C,f.val) D) (hq : 0 ≤ Q)
    (jets : relative (run a U) j p z t C D f m P Q ops) :
    let r := run a U
    integrate (a.topBit j+1) p.domain
      (fun A => ENNReal.ofReal (density r j p z t C D f ops A)) ≤
      ENNReal.ofReal (feeAt r j p (z,C,f.val) D m P Q) * ENNReal.ofReal (Real.exp (gain a j)) := by
  intro r
  let ν : Channel := (z,C,f.val)
  have hB : volume (r.polygon j p ν) ≠ ⊤ :=
    ((measure_mono (show r.polygon j p ν ⊆ _ from fun _ hx => domain_ball p hx.1)).trans_lt
      measure_closedBall_lt_top).ne
  have pos (A) : 0 ≤ density r j p z t C D f [] A :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have supp (A) (ho : ¬ ∀ x ∈ A, x.1 ∈ r.polygon j p ν) :
      density r j p z t C D f [] A = 0 := by
    rw [density,Run.partials,coeff_id hc hd f A z t,ite_eq_right ho,abs_zero,zero_mul]
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]
  unfold feeAt
  split
  · exact mass_log hB hq (output_nonneg v c p ν D) pos supp jets
      (base_mass v c four ratio hp hz ht hc hd f rate)
  next h =>
    have zero : (run a U).refill j p (z,C,f.val) D = 0 := le_antisymm (not_lt.mp h) (le_max_left _ _)
    have van (A) : density r j p z t C D f [] A = 0 := by
      rw [density,Run.partials,coeff_id hc hd f A z t]
      simp only [zero,mul_zero,zero_mul,ite_self,abs_zero]
    have off (A) : ENNReal.ofReal (density r j p z t C D f ops A) = 0 := by
      have hA := jets A
      dsimp only at hA
      rw [van,mul_zero] at hA
      exact ENNReal.ofReal_of_nonpos hA
    simp [integrate,off]

theorem inflow (v : a.Valid) (c : a.Cold) (four : (run a U).Four j)
    (ratio : (run a U).Ratio j) (est : JetEstimates (run a U) j) :
    (run a U).Inflow j := by
  let r := run a U
  intro p hp z hz t ht X hx ops len mem
  obtain ⟨m,P,Q,hq,h,b⟩ := est p hp z hz X hx
  change _ ≤ ENNReal.ofReal (a.polynomial j * Real.exp (gain a j))
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_left b _)
  unfold Run.incoming
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun D hd => ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun f => ?_
  have hc := sector_sub hx (show X \ D ⊆ X from Finset.sdiff_subset)
  have sub := Finset.mem_powerset.mp hd
  obtain ⟨ex,jet⟩ := h D hd f
  have mass := single_channel v c four ratio hp hz ht hc (sector_sub hx sub) f ex hq
    (jet t ht ops len mem)
  dsimp only [density] at mass
  rw [Finset.sdiff_union_of_subset sub] at mass
  exact mass

theorem incoming_of_estimates
    (h : Uniform Orient.D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j → r.Four j →
      JetEstimates r j) : Incoming Orient.D := by
  intro w
  filter_upwards [h w] with a he
  intro n v c U hu j hi sp gates four ratio
  exact inflow v c four ratio (he n v c U hu j hi sp gates four)

end Orient.Swap
