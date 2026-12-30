import Orient.Vib.Integrate

/-! One-sided trace integration, including different scales in the same
volume. A supporting line at each mass suffices. The proof by bisection
works for arbitrary choices of minimising tilts at intermediate masses. -/
noncomputable section
open Filter Topology Set Real
namespace Orient.Vib

def SupportsTrace (F T : ℝ → ℝ) (s : ℝ) :=
  ∀ x, s ≤ x → ∀ y, s ≤ y → F x - F y ≤ (y-x)*T x

private lemma subdivide {F T G U : ℝ → ℝ} {s : ℝ}
    (f : SupportsTrace F T s) (g : SupportsTrace G U s)
    (le : ∀ x, s ≤ x → T x ≤ U x) (n : ℕ) {x y : ℝ} (hx : s ≤ x) (h : x ≤ y) :
    F x-F y ≤ G x-G y + (1/2:ℝ)^n * ((y-x)*(U x-U y)) := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero,one_mul]
    linarith [f x hx y (hx.trans h),g y (hx.trans h) x hx,
      mul_le_mul_of_nonneg_left (le _ hx) (sub_nonneg.mpr h)]
  | succ n ih =>
    have l : x ≤ (x+y)/2 := by linarith
    have r : (x+y)/2 ≤ y := by linarith
    rw [pow_succ]
    linarith only [ih hx l,ih (hx.trans l) r]

theorem trace_order {F T G U : ℝ → ℝ} {s : ℝ}
    (f : SupportsTrace F T s) (g : SupportsTrace G U s)
    (le : ∀ x, s ≤ x → T x ≤ U x) {x y : ℝ} (hx : s ≤ x) (h : x ≤ y) :
    F x-F y ≤ G x-G y := by
  have w := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const ((y-x)*(U x-U y))).const_add (G x-G y)
  rw [zero_mul,add_zero] at w
  exact ge_of_tendsto w (.of_forall fun n => subdivide f g le n hx h)

/-- A primitive for a group of side `r`. Its negative derivative has order
`r²/x` for `x = r√t ≤ 1`, and `r²/x^(5/2)` above the crossover. -/
def profile (r t : ℝ) := (1+r*√t)^(-(1/2:ℝ))
def rate (r t : ℝ) := (1+r*√t)^(-(3/2:ℝ))*r/(4*√t)

lemma profile_deriv {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    HasDerivAt (profile r) (-rate r t) t := by
  have w := (((Real.hasDerivAt_sqrt ht.ne').const_mul r).const_add 1).rpow_const
    (p := -(1/2:ℝ)) (Or.inl (by positivity))
  rw [show -(1/2:ℝ)-1 = -(3/2:ℝ) by ring] at w
  convert w using 1
  · rfl
  · unfold rate
    ring

lemma rate_anti {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (h : x ≤ y) :
    rate r y ≤ rate r x := by
  unfold rate
  have hy := hx.trans_le h
  rw [rpow_neg (by positivity),rpow_neg (by positivity)]
  gcongr

lemma profile_support {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    SupportsTrace (profile r) (rate r) s := by
  have m {x y : ℝ} (hx : s ≤ x) (h : x < y) : ∃ z ∈ Ioo x y,
      profile r x-profile r y = (y-x)*rate r z := by
    obtain ⟨z,hz,w⟩ := exists_hasDerivAt_eq_slope (profile r) (fun t => -rate r t) h
      (fun _ ht => (profile_deriv hr ((hs.trans_le hx).trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun _ ht => profile_deriv hr ((hs.trans_le hx).trans ht.1))
    rw [eq_div_iff (sub_pos.mpr h).ne'] at w
    exact ⟨z,hz,by linarith⟩
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz,w⟩ := m hx h
    rw [w]
    exact mul_le_mul_of_nonneg_left (rate_anti hr (hs.trans_le hx) hz.1.le) (sub_nonneg.mpr h.le)
  · simp
  obtain ⟨z,hz,w⟩ := m hy h
  have a := rate_anti hr ((hs.trans_le hy).trans hz.1) hz.2.le
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.le)]

structure GroupRates (ι : Type) where
  side : ι → ℝ
  weight : ι → ℝ
  side_nn : ∀ i, 0 ≤ side i
  weight_nn : ∀ i, 0 ≤ weight i

namespace GroupRates
variable {ι : Type} [Fintype ι] (g : GroupRates ι)
def budget := ∑ i, g.weight i
def residual (t : ℝ) := ∑ i, g.weight i * profile (g.side i) t
def total (t : ℝ) := ∑ i, g.weight i * rate (g.side i) t

lemma bounds (t : ℝ) : 0 ≤ g.residual t ∧ g.residual t ≤ g.budget := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (g.weight_nn i)
    (rpow_nonneg (by have := g.side_nn i; positivity) _),Finset.sum_le_sum fun i _ => ?_⟩
  apply mul_le_of_le_one_right (g.weight_nn i)
  exact rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (mul_nonneg (g.side_nn i) (sqrt_nonneg _))) (by norm_num)

lemma support {F T : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (h : SupportsTrace F T s) :
    SupportsTrace (fun t => F t+g.residual t) (fun t => T t+g.total t) s := by
  intro x hx y hy
  have w : g.residual x - g.residual y ≤ (y-x)*g.total x := by
    rw [residual,residual,← Finset.sum_sub_distrib,total,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,mul_left_comm (y-x)]
    exact mul_le_mul_of_nonneg_left (profile_support (g.side_nn i) hs x hx y hy) (g.weight_nn i)
  linarith [h x hx y hy]

theorem integrate {F T G U : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (f : SupportsTrace F T s) (h : SupportsTrace G U s)
    (bound : ∀ t, s ≤ t → T t ≤ U t + g.total t)
    (large : ∀ ε : ℝ, 0 < ε → ∃ t ≥ s, F t-G t ≤ ε) :
    F s ≤ G s + g.budget := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨t,ht,w⟩ := large ε he
  have d := trace_order f (g.support hs h) bound le_rfl ht
  linarith [(g.bounds t).1,(g.bounds s).2]

end GroupRates
end Orient.Vib
