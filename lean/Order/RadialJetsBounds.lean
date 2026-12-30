import Order.RelativeJets

noncomputable section
open LJ Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet.Radial

variable {X : Cloud} {A B R : ℝ} {f g : Fun} {d : ℕ}

-- Keep the actual constants while taking normalized cell averages.
def Fits (X : Cloud) (A : ℝ) (f : Fun) := ContinuousAt f id ∧ Bound X 8 f A

lemma Fits.mono (h : Fits X A f) (ab : A ≤ B) : Fits X B f :=
  ⟨h.1,h.2.weaken ab⟩

lemma Fits.const (X : Cloud) (c : ℝ) : Fits X |c| (fun _ => c) :=
  ⟨continuousAt_const,fixed_bound X c 8⟩

lemma Fits.add (a : Fits X A f) (b : Fits X B g) :
    Fits X (A+B) (fun u => f u + g u) :=
  ⟨a.1.add b.1,a.2.add b.2⟩

lemma Fits.sub (a : Fits X A f) (b : Fits X B g) :
    Fits X (A+B) (fun u => f u - g u) := by
  simp only [sub_eq_add_neg]
  exact ⟨a.1.add b.1.neg,a.2.add b.2.neg⟩

private lemma scale_bound {k : ℕ} (h : Bound X k f A) (c : ℝ) :
    Bound X k (fun u => c*f u) (|c| * A) := by
  induction k generalizing f with
  | zero =>
    rw [Bound,abs_mul]
    exact mul_le_mul_of_nonneg_left h.value (abs_nonneg _)
  | succ k ih =>
    rw [Bound] at h ⊢
    refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _),
      fun o ho => (h.2.1 o ho).mono fun _ d => d.const_mul c,fun o ho => ?_⟩
    refine (ih (h.2.2 o ho)).congr ?_
    filter_upwards [h.2.1 o ho] with u du
    exact (du.hasDerivAt.const_mul c).deriv.symm

lemma Fits.scale (a : Fits X A f) (c : ℝ) :
    Fits X (|c| * A) (fun u => c*f u) :=
  ⟨continuousAt_const.mul a.1,scale_bound a.2 c⟩

lemma Fits.square (a : Fits X A f) :
    Fits X (2^8*(A*A)) (fun u => f u ^ 2) := by
  simp only [pow_two]
  exact ⟨a.1.mul a.1,a.2.mul a.2⟩

lemma Fits.div (a : Fits X A f) (c : ℝ) :
    Fits X (|c⁻¹| * A) (fun u => f u/c) := by
  simpa only [div_eq_mul_inv,mul_comm c⁻¹] using a.scale c⁻¹

lemma arg_raise {e : ℕ} (hr : 1 ≤ R) (le : d ≤ e) (h : polynomialArg X R d f) :
    polynomialArg X R e f :=
  ⟨h.1,h.2.weaken (pow_le_pow_right₀ hr le)⟩

lemma inv_bound {b : ℝ} (hr : 1 ≤ R) (hb : (R^d)⁻¹ ≤ b) : |b⁻¹| ≤ R^d := by
  have p : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [abs_of_pos (inv_pos.mpr p)]
  simpa only [inv_inv] using inv_anti₀ (by positivity) hb

lemma shift_args {lo hi : ℝ} {e : ℕ} (hr : 2 ≤ R) (h : polynomialArg X R e g)
    (hl : (R^d)⁻¹ ≤ lo) (gap : (R^d)⁻¹ ≤ hi-lo) (hu : hi ≤ R^d) :
    polynomialArg X R (d+max d e+1) (fun u => (hi-g u)/(hi-lo)) ∧
    polynomialArg X R (d+max d e+1) (fun u => (g u-lo)/(hi-lo)) := by
  have r : 1 ≤ R := by linarith
  have lp := (show 0 < (R^d)⁻¹ by positivity).trans_le hl
  have le : lo ≤ hi := sub_nonneg.mp (by exact (show 0 ≤ (R^d)⁻¹ by positivity).trans gap)
  let M := R^(max d e)
  have up : hi ≤ M := hu.trans (pow_le_pow_right₀ r (le_max_left _ _))
  have a := (Fits.const X lo).mono ((abs_of_pos lp).le.trans (le.trans up))
  have b := (Fits.const X hi).mono ((abs_of_pos (lp.trans_le le)).le.trans up)
  have c : Fits X M g := arg_raise r (le_max_right _ _) h
  have cost : |(hi-lo)⁻¹| * (M+M) ≤ R^(d+max d e+1) := by
    have mn := c.2.nonneg
    rw [pow_succ,pow_add]
    refine (mul_le_mul_of_nonneg_right (inv_bound r gap) (add_nonneg mn mn)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hr
      (show 0 ≤ R^d * M by positivity))
  exact ⟨((b.sub c).div _).mono cost,((c.sub a).div _).mono cost⟩

end Orient.Swap.Jet.Radial
