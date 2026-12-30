import Order.StrongFlowJets

/-! The logarithmic increment. Each new spatial derivative of an inverse
uses only lower order derivatives of the inverse and the original field. -/
noncomputable section
open LJ Set Filter Topology
namespace Orient.Evo.StrongFlow
open Concrete SectorPartials

variable {k n : ℕ} {s : Set (Sector k)} {a : Axis k} {M : ℝ} {F G P : Family k}

def AboveOne (s : Set (Sector k)) (F : Family k) :=
  ∀ t ∈ time, ∀ x ∈ s, 1 ≤ F t x

private lemma inv_le {x : ℝ} (h : 1 ≤ x) : |x⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
  exact inv_le_one_of_one_le₀ h

private lemma Along.inv (h : Along s a F P) (pos : AboveOne s F) :
    Along s a F⁻¹ (-P * F⁻¹ * F⁻¹) := by
  intro t ht x hx
  have ne : (F t ∘ line x a.1 a.2) 0 ≠ 0 := by
    rw [Function.comp_apply, line_zero]
    exact (zero_lt_one.trans_le (pos t ht x hx)).ne'
  have d := (h t ht x hx).inv ne
  rw [Function.comp_apply, line_zero, div_eq_mul_inv, ← inv_pow, pow_two, ← mul_assoc] at d
  exact d

private lemma inv_level (h : Level s M F G) (pos : AboveOne s F) {N : ℝ}
    (le : max 1 M ≤ N) : Level s N F⁻¹ (-G * F⁻¹ * F⁻¹) := by
  intro t ht x hx
  have p := pos t ht x hx
  obtain ⟨d, _, b⟩ := h t ht x hx
  have e := d.inv (zero_lt_one.trans_le p).ne'
  rw [div_eq_mul_inv, ← inv_pow, pow_two, ← mul_assoc] at e
  have l := inv_le p
  refine ⟨e, l.trans ((le_max_left _ _).trans le), ?_⟩
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.neg_apply, abs_mul, abs_neg]
  exact ((mul_le_of_le_one_right (by positivity) l).trans
    (mul_le_of_le_one_right (abs_nonneg _) l)).trans (b.trans ((le_max_right _ _).trans le))

def inverseBound (M : ℝ) : ℕ → ℝ
  | 0 => max 1 M
  | n+1 => max (max 1 M)
      (productBound n (productBound n M (inverseBound M n)) (inverseBound M n))

lemma Track.inv (h : Track s M n F G) (pos : AboveOne s F) :
    Track s (inverseBound M n) n F⁻¹ (-G * F⁻¹ * F⁻¹) := by
  induction n with
  | zero => exact inv_level h.level pos le_rfl
  | succ n ih =>
    rw [inverseBound]
    refine ⟨inv_level h.level pos (le_max_left _ _), fun a => ?_⟩
    obtain ⟨P, Q, f, g, next⟩ := h.2 a
    have v := f.inv pos
    have u := ih h.lower
    refine ⟨_, _, v, (g.neg.mul v).mul v, ?_⟩
    have step := (next.neg.mul u).mul u
    have eq :
        (-Q * F⁻¹ + -G * (-P * F⁻¹ * F⁻¹)) * F⁻¹ + -G * F⁻¹ * (-P * F⁻¹ * F⁻¹) =
        (-Q * F⁻¹ + -P * (-G * F⁻¹ * F⁻¹)) * F⁻¹ + -P * F⁻¹ * (-G * F⁻¹ * F⁻¹) := by
      ring
    rw [eq]
    exact step.enlarge (le_max_right _ _)

def logarithm (F : Family k) : Family k := fun t x => Real.log (F t x)

private lemma Along.log (h : Along s a F P) (pos : AboveOne s F) :
    Along s a (logarithm F) (P * F⁻¹) := by
  intro t ht x hx
  have ne : (F t ∘ line x a.1 a.2) 0 ≠ 0 := by
    rw [Function.comp_apply, line_zero]
    exact (zero_lt_one.trans_le (pos t ht x hx)).ne'
  have d := (h t ht x hx).log ne
  simp only [Function.comp_apply, line_zero, div_eq_mul_inv] at d
  exact d

def logBound (M : ℝ) (n : ℕ) := max M (productBound n M (inverseBound M n))

lemma Track.log (h : Track s M (n+1) F G) (pos : AboveOne s F) :
    Track s (logBound M n) (n+1) (logarithm F) (G * F⁻¹) := by
  constructor
  · intro t ht x hx
    obtain ⟨d, f, g⟩ := h.level t ht x hx
    have p := pos t ht x hx
    have z := zero_lt_one.trans_le p
    have e := d.log z.ne'
    rw [div_eq_mul_inv] at e
    refine ⟨e, le_trans ?_ (le_max_left _ _), le_trans ?_ (le_max_left _ _)⟩
    · rw [logarithm, abs_of_nonneg (Real.log_nonneg p)]
      exact (Real.log_le_sub_one_of_pos z).trans
        ((sub_le_self _ zero_le_one).trans ((le_abs_self _).trans f))
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.inv_apply, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le p)).trans g
  intro a
  obtain ⟨P, Q, f, g, next⟩ := h.2 a
  refine ⟨_, _, f.log pos, g.mul (f.inv pos), ?_⟩
  rw [show Q * F⁻¹ + G * (-P * F⁻¹ * F⁻¹) =
    Q * F⁻¹ + P * (-G * F⁻¹ * F⁻¹) by ring]
  exact (next.mul (h.lower.inv pos)).enlarge (le_max_right _ _)

end Orient.Evo.StrongFlow
