import Orient.Evo.Dyn.Bounds

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

lemma poisson_first (k : ℝ) (hk : 0 ≤ k) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-k)*k^n/n.factorial) * n = ENNReal.ofReal k := by
  rw [← Nat.succ_injective.tsum_eq (f := fun n : ℕ =>
    ENNReal.ofReal (Real.exp (-k)*k^n/n.factorial) * n) (by
      rintro (_|n) h
      · exact (h (by simp)).elim
      exact ⟨n,rfl⟩)]
  refine Eq.trans ?_ ((congrArg (ENNReal.ofReal k * ·) (poisson k hk)).trans (mul_one _))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hk,
    pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  congr 1
  field_simp

namespace Stage
variable (h : Stage r j p)
include h

lemma iteration (n : ℕ) : MeasTest (fun _ => (attempt r p j)^[n] (bill r j p)) :=
  h.kernel.iter_meas (MeasTest.tally.install h.bits (j+1)) n

lemma attempt_unit (n : ℕ) : Constant r j p ((attempt r p j)^[n] 1) 1 := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.s.step _ (Nat.lt_succ_self _) _ ih

lemma iterate_shift (n : ℕ) {X} (ok : r.sectorOK j p X) (c : ℕ) :
    (attempt r p j)^[n] (bill r j p) X c = c + iterate r j p (bill r j p) n X := by
  induction n generalizing X c with
  | zero => simp [iterate,bill_value h.s ok]
  | succ n ih =>
    let f := (attempt r p j)^[n] (bill r j p)
    have t : Agree r j p (shift f c) (f + fun _ _ => (c:ℝ≥0∞)) := by
      intro Y hy k
      change f Y (c+k) = f Y k + c
      unfold f
      rw [ih hy,ih hy,Nat.cast_add]
      ac_rfl
    have m := h.kernel.attempt_scalar (h.iteration n) (points ∅)
    have e : attempt r p j (fun _ _ => (c:ℝ≥0∞)) X 0 = c := by
      have u := congrFun (congrFun (attempt_scale (ENNReal.natCast_ne_top c) r j p 1) X) 0
      have q : attempt r p j 1 X 0 = 1 := h.attempt_unit 1 X ok 0
      simpa only [Pi.one_apply,mul_one,q] using u
    have u := t.attempt (h.s.refill _ (Nat.lt_succ_self _)) X ok 0
    rw [← shift_attempt,attempt_add (f := f) m] at u
    simp only [shift,add_zero,Pi.add_apply,e] at u
    rw [Function.iterate_succ_apply',iterate,Function.iterate_succ_apply',add_comm (c:ℝ≥0∞)]
    exact u

lemma iterate_add (n : ℕ) {X} (ok : r.sectorOK j p X) :
    iterate r j p (bill r j p) (n+1) X =
      iterate r j p (bill r j p) 1 X + nextFn r j p (iterate r j p (bill r j p) n) X := by
  let f := liftTest (iterate r j p (bill r j p) n)
  have e : Agree r j p ((attempt r p j)^[n] (bill r j p)) (bill r j p + f) := by
    intro Y hy c
    rw [h.iterate_shift n hy,Pi.add_apply,Pi.add_apply,bill_value h.s hy]
    rfl
  have m : MeasAttempt r p j (bill r j p) := h.kernel.attempt_scalar (h.iteration 0) (points ∅)
  have a := e.attempt (h.s.refill _ (Nat.lt_succ_self _)) X ok 0
  rw [attempt_add m] at a
  rw [iterate,Function.iterate_succ_apply']
  exact a

lemma depart_le {X} (ok : r.sectorOK j p X) : depart r j p X ≤ 1 := by
  refine le_trans ?_ (h.s.step j (Nat.lt_succ_self _) 1 (fun _ _ _ => rfl) X ok 0).le
  unfold depart attempt
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine lintegral_mono fun z => le_add_left ?_
  simp only [Pi.one_apply,mul_one]
  exact le_rfl

lemma iterate_bound (n : ℕ) :
    Bounded r j p (iterate r j p (bill r j p) n) (n * fee r j) := by
  induction n with
  | zero => exact fun X ok => by simp [iterate,bill_value h.s ok]
  | succ n ih =>
    intro X ok
    rw [h.iterate_add n ok,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    refine add_le_add ((bill_attempt h.s h.size ok).trans
      (mul_le_of_le_one_right bot_le (h.depart_le ok))) ?_
    exact h.next_bound ih (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) X ok

lemma iterate_nice (n : ℕ) : Nice r j p (iterate r j p (bill r j p) n) :=
  ⟨test_zero (h.iteration n) (points ∅),_,ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top,h.iterate_bound n⟩

lemma extra_nice : Nice r j p (extra r j p) := by
  have m := h.kernel.jump_meas (h.iteration 0)
  let k := intensity r j p
  refine ⟨test_zero m (points ∅),ENNReal.ofReal k * fee r j,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,fun X hx => ?_⟩
  rw [← poisson_first k (intensity_nonneg h.s),← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [mul_assoc _ (n:ℝ≥0∞) (fee r j)]
  exact mul_le_mul_of_nonneg_left (h.iterate_bound n X hx) bot_le

end Stage
end Orient.Evo.Dyn
