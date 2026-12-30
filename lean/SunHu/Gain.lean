import SunHu.Nets
import SunHu.Strips

/-! The two different reserves in §5.3. The first one is independent
of all the constants used for the exits. -/
open Real Filter
noncomputable section
namespace SunHu.Gain

def overhead (C β B : ℝ) := C*(1+log (Scale.R β B 0)+log B+log β)
def saving (c₀ c₂ β : ℝ) (j : ℕ) := c₀*β + c₂*β*(j+1)

theorem overhead_small {C B d : ℝ} (hc : 0 < C) (hb : 1 ≤ B) (hd : 0 < d) :
    ∀ᶠ β : ℝ in atTop, overhead C β B ≤ d*β := by
  filter_upwards [Scale.small_log (C*(1+log 4+log B)) (3*C) d hd,
    eventually_ge_atTop 1] with t h p
  have a := Scale.log_size hb p 0
  have g : 0 < Scale.R t B 0 := by nlinarith [Scale.lower hb t 0]
  have k := log_le_log g (show Scale.R t B 0 ≤ Scale.size t B 0 by
    unfold Scale.size; linarith)
  rw [Nat.cast_zero] at a
  unfold overhead
  linarith [mul_le_mul_of_nonneg_left (k.trans a) hc.le]

/-- Final pointwise absorption before averaging in the record variables.
D compares W to W+, K gives the second bound in (5.2). -/
theorem reserve {g h C D K B : ℝ} (hg : 0 < g) (hh : 0 < h) (hc : 0 < C)
    (hd : 0 < D) (hk : 0 < K) (hb : 1 ≤ B) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ β : ℝ in atTop,
    ∀ (j : ℕ) (W P I M : ℝ), 0 ≤ W → 1 ≤ P → 0 ≤ I → β ≤ M →
    W ≤ D*P → (j:ℝ)+1 ≤ K*(W+I) →
    C*(1+β/M^2) + overhead C β B*(W+I) - g*β*P - h*β*I ≤
    -saving (g/4) c₂ β j := by
  let d := min (g/(4*D)) (h/4)
  have pos : 0 < d := by unfold d; positivity
  refine ⟨d/K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (8*C/g),
    overhead_small hc hb pos] with t p big ov j W P I M hw hp hi hm w hor
  have q : 0 < t := by linarith
  have r : 0 < M := by linarith
  have e : C*(1+t/M^2) ≤ g*t/4 := by
    have a : t/M^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    nlinarith [(div_le_iff₀ hg).mp big]
  have f := mul_le_mul_of_nonneg_right ov (add_nonneg hw hi)
  have x : d*(4*D) ≤ g := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have y : d ≤ h/4 := min_le_right _ _
  have a := mul_le_mul_of_nonneg_left w (mul_pos pos q).le
  have b := mul_le_mul_of_nonneg_right x (by have : 0 < P := (by linarith); positivity : 0 ≤ t*P)
  have c := mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ t*I)
  have z := mul_le_mul_of_nonneg_left hor (by positivity : 0 ≤ d/K*t)
  rw [show d/K*t*(K*(W+I)) = d*t*(W+I) by field_simp] at z
  unfold saving
  linarith [mul_le_mul_of_nonneg_left hp (mul_pos hg q).le,
    mul_nonneg (mul_pos hh q).le hi]

/-- A logarithmic volume factor is paid from the scale-dependent
reserve, even when j is arbitrarily large. -/
theorem channel_gain {B c₀ c₂ C : ℝ} (hb : 1 ≤ B)
    (hh : 0 < c₂) (hc : 0 ≤ C) (a : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ (j : ℕ) (X H : ℝ),
      X ≤ -saving c₀ c₂ β j + a + C*log (Scale.size β B j) + H →
      H ≤ c₀*β/2 → X ≤ -saving (c₀/2) (c₂/2) β j := by
  filter_upwards [Scale.absorb_log hb a C (c₂/2) hc (by positivity)]
    with t h j X H u v
  unfold saving at *
  linarith [h j]

theorem ratio_of_log {Zo Zn L : ℝ} (ho : 0 ≤ Zo) (hn : 0 < Zn)
    (h : 0 < Zo → log Zo - log Zn ≤ -L) : Zo ≤ exp (-L)*Zn := by
  rcases ho.eq_or_lt with e|p
  · exact e.symm.le.trans (by positivity)
  rw [←div_le_iff₀ hn,←log_le_iff_le_exp (div_pos p hn),log_div p.ne' hn.ne']
  exact h p

end SunHu.Gain

