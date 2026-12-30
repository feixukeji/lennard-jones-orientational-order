import Orient.Vib.LargeMass

/-! Integrate the two trace regimes using scalar majorants. On complete
tori the square size in Appendix B is proportional to M. For t ≥ t₀ the
power (t/t₀)^(-5/4) corresponds to (mass × M)^(-5/2). -/
noncomputable section
open Real Set Filter Topology
namespace Orient.Vib

private lemma increasing {a b : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (d : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => d x (interior_subset hx))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma integrate_bound {a b : ℝ} {f f' g g' : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (q : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (d : ∀ x ∈ Icc a b, |f' x| ≤ g' x) :
    |f b-f a| ≤ g b-g a := by
  have p := increasing hab (f := fun t => g t+f t) (f' := fun t => g' t+f' t)
    (fun x hx => (q x hx).add (h x hx))
    (fun x hx => by linarith [(abs_le.mp (d x hx)).1])
  have m := increasing hab (f := fun t => g t-f t) (f' := fun t => g' t-f' t)
    (fun x hx => (q x hx).sub (h x hx))
    (fun x hx => sub_nonneg.mpr (abs_le.mp (d x hx)).2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma high_primitive {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (B : ℝ) :
    HasDerivAt (fun x : ℝ => -(4*B*s)*(x/s)^(-(1/4:ℝ)))
      (B*(t/s)^(-(5/4:ℝ))) t := by
  have d := (((hasDerivAt_id' t).div_const s).rpow_const (p := -(1/4:ℝ))
    (Or.inl (by positivity))).const_mul (-(4*B*s))
  rw [show -(1/4:ℝ)-1 = -(5/4:ℝ) by ring] at d
  convert d using 1
  field_simp

private lemma low_primitive {t : ℝ} (ht : 0 < t) (B : ℝ) :
    HasDerivAt (fun x => B*x*(2-log x)) (B*(1-log t)) t := by
  have d := ((hasDerivAt_id' t).const_mul B).mul
    ((hasDerivAt_const t (2:ℝ)).sub (Real.hasDerivAt_log ht.ne'))
  convert d using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

variable {L M : ℕ} {w : Field L → ℝ} {v : Field M → ℝ} {B : ℝ}

lemma high_mass (hl : 0 < L) (hm : 0 < M) (hw : Weight w) (hv : Weight v)
    (b : 0 ≤ B) {s : ℝ} (hs : 0 < s)
    (bound : ∀ t, s ≤ t → |trace w t-trace v t| ≤ B*(t/s)^(-(5/4:ℝ))) :
    |freeLog w s-freeLog v s| ≤ 4*B*s := by
  have d := (hw.large_mass hl).sub (hv.large_mass hm)
  simp only [add_sub_add_right_eq_sub,sub_self] at d
  have u := (d.sub_const (freeLog w s-freeLog v s)).abs
  rw [zero_sub,abs_neg] at u
  apply le_of_tendsto u
  filter_upwards [eventually_ge_atTop s] with t ht
  have a := integrate_bound (f := fun x => freeLog w x-freeLog v x)
    (f' := fun x => -trace w x- -trace v x)
    (g := fun x => -(4*B*s)*(x/s)^(-(1/4:ℝ))) (g' := fun x => B*(x/s)^(-(5/4:ℝ))) ht
    (fun x hx => (hw.derivative (hs.trans_le hx.1)).sub (hv.derivative (hs.trans_le hx.1)))
    (fun _ hx => high_primitive hs (hs.trans_le hx.1) _)
    (fun x hx => by rw [neg_sub_neg,abs_sub_comm]; exact bound x hx.1)
  rw [div_self hs.ne',Real.one_rpow,mul_one] at a
  have n := mul_nonneg (by positivity : 0 ≤ 4*B*s)
    (Real.rpow_nonneg (div_nonneg (hs.le.trans ht) hs.le) (-(1/4:ℝ)))
  exact a.trans (by linarith)

lemma low_mass (hw : Weight w) (b : 0 ≤ B) {u s : ℝ} (hu : 0 < u) (hs : u ≤ s)
    (hs' : s ≤ 1) (bound : ∀ t ∈ Icc u s, trace w t ≤ B*(1-log t)) :
    |freeLog w s-freeLog w u| ≤ B*s*(2-log s) := by
  have a := integrate_bound (f := freeLog w) (f' := fun x => -trace w x)
    (g := fun x => B*x*(2-log x)) (g' := fun x => B*(1-log x)) hs
    (fun _ hx => hw.derivative (hu.trans_le hx.1))
    (fun _ hx => low_primitive (hu.trans_le hx.1) _)
    (fun x hx => by
      rw [abs_neg,abs_of_nonneg (hw.trace_nn (hu.trans_le hx.1))]
      exact bound x hx)
  exact a.trans (sub_le_self _ (mul_nonneg (by positivity)
    (by linarith [Real.log_nonpos hu.le (hs.trans hs')])))

def TracePair (w : Field L → ℝ) (v : Field M → ℝ) (B : ℝ) :=
  (∀ t ∈ Icc (startMass L) (startMass M), trace w t ≤ B*(1-log t)) ∧
  ∀ t, startMass M ≤ t → |trace w t-trace v t| ≤ B*(t/startMass M)^(-(5/4:ℝ))

theorem trace_integrate (hm : 0 < M) (hle : M ≤ L) (hw : Weight w) (hv : Weight v)
    (b : 0 ≤ B) (bound : TracePair w v B) :
    |freeLog w (startMass L)-freeLog v (startMass M)| ≤ error (4*B) M := by
  have hl := hm.trans_le hle
  have x : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have y : (M:ℝ) ≤ L := by exact_mod_cast hle
  have p : 0 < startMass M := by unfold startMass; positivity
  have q : 0 < startMass L := by unfold startMass; positivity
  have d : startMass L ≤ startMass M := one_div_le_one_div_of_le (by positivity)
    (by gcongr)
  have e : startMass M ≤ 1 := (div_le_one (by positivity : 0 < 2*(M:ℝ)^2)).mpr (by nlinarith)
  have a := low_mass hw b q d e bound.1
  rw [abs_sub_comm] at a
  have c := high_mass hl hm hw hv b p bound.2
  refine (abs_sub_le _ (freeLog w (startMass M)) _).trans ((add_le_add a c).trans ?_)
  unfold startMass error
  rw [one_div,Real.log_inv,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  field_simp
  linarith [mul_nonneg b (Real.log_nonneg x),mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) b]

end Orient.Vib
