import Order.JumpBill

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete FinVol Cpl

theorem jump_dual (w : Window) {K : ℝ} (hk : 0 < K) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      (G : Net b p y l a.analytic), Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → separated p a.η (b.placed p y) →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ T ≥ (1:ℝ), ∀ N (S : ℕ → Shell b), (∀ k < N, (S k).valid p y (T*2^k)) →
      ∀ v, jumpBill K T N S v ≤ A*G.gradient true v := by
  let d := baseLength w
  have hd : 0 < d := base_pos w
  have hc : 0 < countFactor d := by unfold countFactor; positivity
  have hv : 0 < valueFactor d := by unfold valueFactor; positivity
  refine ⟨8*K*countFactor d*valueFactor d, by positivity, ?_⟩
  filter_upwards [analytic_range w, buffer_range w, FinVol.domains w] with a q limits dom
  intro l mem b p y G buf card sep fixed T ht N S valid v
  have low : d ≤ l := (limits l mem).1
  have rate := jump_rate hk ht N hc.le (mul_nonneg hv.le (G.gradient_nn true v))
  refine le_trans ?_ (rate.trans_eq (mul_assoc _ _ _).symm)
  unfold jumpBill
  refine sum_le_sum fun k h => ?_
  have scale : 1 ≤ T*2^k := one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (by norm_num))
  have rows := partner_count hd low scale (dom.margin _ mem).eta (limits l mem).2 q.1
    card sep buf
  have jumps := Shell.jump_sum (valid k (mem_range.mp h)) v rows
  have fee := G.partner_value hd low scale q.1 q.2 buf card fixed true v
  rw [mul_right_comm (valueFactor d)] at fee
  have pos := zero_lt_one.trans_le scale
  exact mul_le_mul_of_nonneg_left (jumps.trans (mul_le_mul_of_nonneg_left fee
    (by positivity))) (by positivity)

theorem extra_work (w : Window) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ T ≥ (1:ℝ), ∀ {b : Record} {p : Period} {y : b.Space}
      (N : ℕ) (S : ℕ → Shell b), (∀ k < N, (S k).valid p y (T*2^k)) →
      ContDiff ℝ 2 (extras a p y N S) ∧ ∀ u, |extras a p y N S u| ≤ jumpBill K T N S u ∧
        ∀ v, (fderiv ℝ (extras a p y N S) u v)^2 ≤ jumpBill K T N S u * jumpBill K T N S v := by
  obtain ⟨K, hk, work⟩ := shell_work w
  refine ⟨K, hk, ?_⟩
  filter_upwards [work] with a est
  intro T ht b p y N S valid
  have part (k) (h : k ∈ range N) := est (T*2^k)
    (one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (by norm_num))) (valid k (mem_range.mp h))
  have sm (k) (h : k ∈ range N) := (part k h).1
  refine ⟨ContDiff.sum sm, fun u => ⟨?_, fun v => ?_⟩⟩
  · unfold extras jumpBill
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k h => ((part k h).2 u).1)
  have diff (k) (h : k ∈ range N) := (sm k h).differentiable (by norm_num) u
  have nn (x : b.Space) (k : ℕ) (_ : k ∈ range N) :
      0 ≤ K/(T*2^k)^8 * jumpSize (S k) x :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  unfold extras jumpBill
  rw [fderiv_fun_sum diff, _root_.sum_apply]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul (range N) (nn u) (nn v)
    fun k h => ((part k h).2 u).2 v

end Orient.Vib.Pinned
