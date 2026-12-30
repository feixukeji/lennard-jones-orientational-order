import Order.ChartSpin

/-! A fixed endpoint costs at most the path length squared after
summing over all roots. This bound will be used inside the sum of
edge energies in a larger patch. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete Wedge

variable {ι : Type} {I : Finset ι} {N : ℕ}

lemma common_endpoint (X : ι → Patch) {K : ℝ}
    (step : ∀ v ∈ ball N, ∀ j : Fin 6, (∑ s ∈ I, ‖X s (v+eu j)-X s v‖^2) ≤ K)
    {v : Lattice} (hv : v ∈ ball N) :
    (∑ s ∈ I, ‖X s v-X s 0‖^2) ≤ (hex v:ℝ)^2*K := by
  have room (j : ℕ) : hex (pointAt v j) ≤ j := by
    induction j with
    | zero => rw [start]; exact le_rfl
    | succ j ih =>
      rw [increment]
      exact Rec.Fibre.in_ball.mp (Rec.Fibre.step_mem (Rec.Fibre.in_ball.mpr ih) _)
  let Y (s : ι) (j : ℕ) := X s (pointAt v j)
  let Δ (s : ι) (j : ℕ) := Y s (j+1) - Y s j
  have price (s : ι) :
      ‖X s v-X s 0‖^2 ≤ hex v * ∑ j ∈ range (hex v), ‖Δ s j‖^2 := by
    have e : ∑ j ∈ range (hex v), Δ s j = X s v - X s 0 := by
      rw [sum_range_sub (Y s)]
      simp only [Y,finish,start]
    rw [← e]
    simpa only [card_range] using Mod.sum_square (range (hex v)) (Δ s)
  have per (j) (hj : j ∈ range (hex v)) : (∑ s ∈ I, ‖Δ s j‖^2) ≤ K := by
    have small := (room j).trans ((mem_range.mp hj).le.trans (Rec.Fibre.in_ball.mp hv))
    simp only [Δ,Y,increment]
    exact step _ (Rec.Fibre.in_ball.mpr small) _
  refine (sum_le_sum (fun s _ => price s)).trans ?_
  rw [← mul_sum,sum_comm,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum per).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul])) (Nat.cast_nonneg _)

lemma patch_sum (X : ι → Patch) {K : ℝ}
    (step : ∀ v ∈ ball N, ∀ j : Fin 6, (∑ s ∈ I, ‖X s (v+eu j)-X s v‖^2) ≤ K) :
    (∑ s ∈ I, patchEnergy (X s) N) ≤ (ball N).card*(6*K) := by
  unfold patchEnergy patchCost
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ ball N, 6*K) (sum_le_sum fun v hv => ?_)
    (by rw [sum_const,nsmul_eq_mul])
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun k _ => step v hv k).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

lemma weighted_endpoint (X : ι → Patch) (d : ι → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (step : ∀ v ∈ ball N, ∀ j : Fin 6,
      (∑ s ∈ I, (1+d s)^2 * ‖X s (v+eu j)-X s v‖^2) ≤ 16*K)
    (deep : ∀ s ∈ I, 4*N ≤ d s) {v : Lattice} (hv : v ∈ ball N) :
    (∑ s ∈ I, ‖X s v-X s 0‖^2) ≤ K := by
  let Z (s) : Patch := (1+d s) • X s
  have eq (s) (w u : Lattice) :
      ‖Z s w - Z s u‖^2 = (1+d s)^2 * ‖X s w-X s u‖^2 := by
    rw [show Z s = (1+d s) • X s from rfl,Pi.smul_apply,Pi.smul_apply,← smul_sub,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have unit : (0:ℝ) < 1+4*(N:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos unit 2)
  rw [mul_sum]
  have bound := common_endpoint (I := I) (N := N) (K := 16*K) Z
    (fun w hw i => by simp_rw [eq]; exact step w hw i) hv
  refine le_trans ?_ (bound.trans ?_)
  · refine sum_le_sum fun s hs => ?_
    rw [eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ unit.le
      (add_le_add le_rfl (deep s hs)) 2) (sq_nonneg _)
  rw [← mul_assoc,show (hex v:ℝ)^2*16 = (4*(hex v:ℝ))^2 by ring]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hk
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Rec.Fibre.in_ball.mp hv))
    (by norm_num : (0:ℝ) ≤ 4)).trans (le_add_of_nonneg_left zero_le_one)

end Orient.Vib.Pinned
