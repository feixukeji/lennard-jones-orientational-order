import Order.GasEnergyPacking
import Order.GasEnergyTree

noncomputable section
open LJ LJ.Local LJ.Exp Finset
open scoped Classical ContDiff
namespace Orient.Evo.Gas
open Thin

variable {k : ℕ} {w : Window} {η : ℝ}

lemma long_period (hη : 0 < η) {q : Option Period}
    (h : ∀ p, q = some p → 10+η ≤ p.L) : ∀ p, q = some p → 4 < p.L :=
  fun p e => by linarith [h p e]

private lemma weight_rows (hη : 0 < η) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ q : Option Period, (∀ p, q = some p → 10+η ≤ p.L) →
    ∀ k (x : Args k), (∀ i j, i ≠ j → η < sepDist q (x i) (x j)) →
    ∀ a, ∑ i, weight q (x i) (x a) ≤ B := by
  obtain ⟨B,hB,b⟩ := kd_pack hη
  refine ⟨B,hB,fun q hq k x hx a => ?_⟩
  cases q with
  | none =>
    have sep : Sep η x univ := fun i _ j _ ne => (hx i j ne).le
    simpa only [kd_six,weight,sepDist] using b univ x sep (x a)
  | some p =>
    have hp := long_period hη hq p rfl
    exact (sum_le_sum fun i _ => K6_le_envelope hp (x i) (x a)).trans
      (packed b (by linarith [hq p rfl] : η ≤ p.L) hx _)

namespace Kernel
variable (K : Kernel w η)

lemma operations (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ 8 → ∀ q : Option Period, (∀ p, q = some p → 10+η ≤ p.L) →
    ∀ k (x : Args k), (∀ i j, i ≠ j → η < sepDist q (x i) (x j)) →
    ∀ o : Fin r → Op k,
      |mixed (List.ofFn o) (total (K.field q)) x univ| ≤ C * tree q x o := by
  obtain ⟨A,hA,b⟩ := K.uniform
  obtain ⟨B,hB,row⟩ := weight_rows hη
  obtain ⟨D,hD,env⟩ := envelope_six
  have hD' := one_pos.trans_le hD
  have hB' := one_pos.trans_le hB
  refine ⟨A*D*B,by positivity,fun r hr hr' q hq k x hx o =>
    tree_bound (K.field_smooth (long_period hη hq)) (mul_pos hA hD').le hB
      (row q hq k x hx) ?_ o hr⟩
  intro i j n hn
  have jet := b n (hn.trans hr')
  cases q with
  | none =>
    have t := jet (x i-x j)
    rw [kd_six] at t
    exact t.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA.le hD)
      (weight_nn none (x i) (x j)))
  | some p =>
    have hp := long_period hη hq p rfl
    rw [mul_assoc]
    exact (K.bound_images hp Function.injective_id jet (x i-x j)).trans
      (mul_le_mul_of_nonneg_left (env p hp _ _) hA.le)

private lemma compare {p : Period} (hp : 4 < p.L) (x : Args k) (o : Op k) :
    mixed [o] (total (K.field p)) x univ - mixed [o] (total (K.field none)) x univ =
      mixed [o] (total (images p (Subtype.val : Remote → Lattice) K.f)) x univ := by
  have sm {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) :
      SmoothOn 1 Set.univ (total (k := k) g) :=
    fun A => ((smooth_total hg A).of_le (by simp)).contDiffOn
  have hg := K.smooth_images hp Function.injective_id
  rw [← images_sub _ (K.summable hp),total_sub,
    mixed_sub isOpen_univ (sm hg) (sm K.smooth) [o] le_rfl (Set.mem_univ x)]
  rfl

lemma comparison (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ p : Period, 10+η ≤ p.L → ∀ z r, 8*r ≤ p.L →
    ∀ k (x : Args k) (o : Op k), (∀ i, x i ∈ Metric.closedBall z r) →
    (∀ i j, i ≠ j → η < sepDist p (x i) (x j)) →
    |mixed [o] (total (K.field p)) x univ - mixed [o] (total (K.field none)) x univ| ≤
      C / (1+r-‖x o.1-z‖)^4 := by
  obtain ⟨A,hA,b⟩ := K.uniform
  refine ⟨A*(2/(min 1 η)^2),by positivity,fun p hL z r hR k x o ball hx => ?_⟩
  have hp : 4 < p.L := by linarith
  let v := (Subtype.val : Remote → Lattice)
  have hv : Function.Injective v := Subtype.val_injective
  let W (i) := A * images p v (kd 6) (x i-x o.1)
  have nn (i) : 0 ≤ W i := mul_nonneg hA.le (tsum_nonneg fun _ => (kd_pos _ _).le)
  rw [K.compare hp]
  refine (row_bound (K.smooth_images hp hv) [o] x o (by simp) W nn ?_).trans ?_
  · intro i _ n hn
    have jet := K.bound_images hp hv (b n (hn.trans (by simp)))
    exact ⟨(jet _).trans_eq (by unfold W v; rw [remote_sym hp]),jet _⟩
  unfold W
  rw [← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (remote_row hη hL hR ball hx _) hA.le

end Kernel
end Orient.Evo.Gas
