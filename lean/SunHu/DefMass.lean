import SunHu.DefLedger
import SunHu.Channel

/-! Aggregating all positive branches and using (5.1) in §6.2 and
§9.1. Neither the event mass nor its logarithm is an input to the
record criterion. The old mass refers to the fixed-coordinate integral
before sampling the reference chart. -/
open Real Filter MeasureTheory
noncomputable section
namespace SunHu.Defect

variable {b : Bounds} {β μ d : ℝ} {s : Stage b β μ} {j : ℕ} {book : Book β μ}

def Encoded (s : Stage b β μ) (j : ℕ) (book : Book β μ) :=
  ∀ l, ∀ᵐ x ∂book.domain.volume l, ∀ i, ∀ᵐ y ∂book.sample l x i, ∀ k,
    0 < (book.page l x i y k).mass β μ →
      Nonempty (Specimen s j (book.page l x i y k) (book.price l x i y k))

theorem Encoded.mass_bound (e : Encoded s j book) (r : b.Ready β d) :
    book.mass ≤ exp (s.reference j - Gain.saving b.c₀ d β j) := by
  apply book.aggregate
  intro l
  filter_upwards [e l] with x hx i
  filter_upwards [hx i] with y hy k a
  obtain ⟨q⟩ := hy k a
  exact q.log_saving r a

/-- Uniform quantitative form of (5.1) under the estimates on the
individual geometric and vibrational records. Includes j = 0 and
arbitrarily small positive masses. -/
theorem proposition51 (b : Bounds) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ β : ℝ in atTop, ∀ (μ : ℝ) (s : Stage b β μ)
      (j : ℕ) (book : Book β μ), Encoded s j book → 0 < book.mass →
        log book.mass ≤ s.reference j - b.c^2/8*β - d*β*(j+1) := by
  obtain ⟨d,p,a⟩ := b.ready
  refine ⟨d,p,?_⟩
  filter_upwards [a] with β r μ s j book e h
  have z := (log_le_iff_le_exp h).mpr (e.mass_bound r)
  unfold Gain.saving Bounds.c₀ at z
  linarith

/-- Adjustable coding exponential can be reduced before constructing
the stage rates. The fixed term only uses the static coefficient. -/
def Compatible (b : Bounds) (d : ℝ) (a : Constants) :=
  a.B = b.g.B ∧ a.c₀ ≤ b.c₀ ∧ a.c₂ ≤ d

theorem Encoded.bound_at (e : Encoded s j book) (r : b.Ready β d)
    {a : Constants} (c : Compatible b d a) :
    book.mass ≤ exp (s.reference j - Gain.saving a.c₀ a.c₂ β j) := by
  apply (e.mass_bound r).trans
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_left
  have t := zero_lt_one.trans_le r.large
  exact add_le_add (mul_le_mul_of_nonneg_right c.2.1 t.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c.2.2 t.le) (by positivity))

theorem Encoded.exceptional (e : Encoded s j book) (r : b.Ready β d)
    {a : Constants} (c : Compatible b d a) {Z : ℝ} (T : Trial) (p : 0 < Z)
    (id : T.fail = book.mass/Z)
    (ideal : s.reference j - (a.C+a.C*log (Scale.size β a.B j)) ≤ log Z) :
    a.Exceptional β j T :=
  ⟨Z,book.mass,s.reference j,p,book.nonnegative,id,ideal,
    fun t => (log_le_iff_le_exp t).mpr (e.bound_at r c)⟩

theorem Encoded.periodic (e : Encoded s j book) (r : b.Ready β d)
    {a : Constants} (c : Compatible b d a) {K C periodic : ℝ}
    (pos : 0 < book.mass)
    (fit : 0 < C) (cap : log C + 2*log 100 ≤ K) (h : 2 ≤ K)
    (image : periodic ≤ log book.mass + log (C*(b.g.M β j)^2)) :
    periodic ≤ s.reference j - Gain.saving a.c₀ a.c₂ β j +
      K*(1+log (Scale.R β a.B j)) := by
  have z := (log_le_iff_le_exp pos).mpr (e.bound_at r c)
  have big := b.g.R_big r.large j
  have m := b.g.rp r.large j
  rw [Geometry.M,log_mul fit.ne' (by positivity),log_pow,
    log_mul (by norm_num) m.ne', Nat.cast_ofNat] at image
  rw [c.1]
  change periodic ≤ s.reference j - Gain.saving a.c₀ a.c₂ β j +
      K*(1+log (b.g.R β j))
  linarith [mul_le_mul_of_nonneg_right h (log_nonneg big)]

end SunHu.Defect
