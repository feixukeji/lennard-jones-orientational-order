import Orient.Thin.PairGradient
import Orient.Thin.Sensitivity
import Orient.Thin.InsertRatio

/-! A single labelled displacement: mark the affected rejected point,
leaving the full probability of all the other rejections. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ContDiff
namespace Orient.Thin
variable {k : ℕ} {η β : ℝ} {p : Period}

def move (x : Fin k → Plane) (i : Fin k) (u : Plane) (t : ℝ) :=
  Function.update x i (x i + t • u)

@[simp] lemma move_zero (x : Fin k → Plane) (i : Fin k) (u : Plane) : move x i u 0 = x := by
  simp [move]

lemma move_diff (x : Fin k → Plane) (i : Fin k) (u : Plane) :
    DifferentiableAt ℝ (move x i u) 0 := by
  apply differentiableAt_pi.mpr
  intro j
  by_cases e : j = i
  · subst j; simp only [move,Function.update_self]; fun_prop
  · simp only [move,Function.update_of_ne e]; exact differentiableAt_const _

lemma speed {f : Plane → ℝ} (hf : Differentiable ℝ f) (x y : Plane)
    {u : Plane} (hu : ‖u‖ ≤ 1) :
    |deriv (fun t : ℝ => f (x+t • u-y)) 0| ≤ ‖fderiv ℝ f (x-y)‖ := by
  have h1 : HasDerivAt (fun t : ℝ => x+t • u-y) u 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x).sub_const y
  have h2 := ((hf _).hasFDerivAt.comp_hasDerivAt 0 h1).deriv
  rw [Function.comp_def,zero_smul,add_zero] at h2
  rw [h2,← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

theorem keep_derivative (w : Window) (hη : 0 < η) (hs : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Period}, 4 < p.L → ∀ {k : ℕ} (x : Fin k → Plane)
      (i : Fin k) {u : Plane}, ‖u‖ ≤ 1 → ∀ A y,
        |deriv (fun t => keep η p A y (move x i u t)) 0| ≤ C * envelope w.n p (x i-y) := by
  obtain ⟨B,hB,h⟩ := periodicEdge_bounds hη 1
  refine ⟨B * 2^w.n,by positivity,fun {p} hp {k} x i {u} hu A y => ?_⟩
  have hl := envelope_nonneg w.n p (x i-y)
  have he {A : Finset (Fin k)} (hi : i ∉ A) (t : ℝ) :
      keep η p A y (move x i u t) = keep η p A y x := by
    exact Finset.prod_congr rfl fun j hj => by
      rw [move,Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  by_cases hi : i ∈ A
  case neg =>
    simp_rw [he hi]
    rw [deriv_const',abs_zero]; positivity
  have hP : 4*η < p.L := by linarith
  have e : (fun t => keep η p A y (move x i u t)) =
      fun t : ℝ => periodicEdge η p (x i+t • u-y) * keep η p (A.erase i) y x := by
    funext t
    rw [← he (Finset.notMem_erase i A) t]
    unfold keep
    rw [← Finset.mul_prod_erase _ _ hi]
    congr 1
    rw [move,Function.update_self,edge_sub]
  have hd := (periodicEdge_smooth hη hP).differentiable (by simp)
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => periodicEdge η p (x i+t • u-y)) 0 :=
    (hd _).comp _ (show DifferentiableAt ℝ (fun t : ℝ => x i+t • u-y) 0 by fun_prop)
  rw [e,deriv_mul_const hdiff,abs_mul,abs_of_nonneg (keep_bounds _ _ _ _ _).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (keep_bounds _ _ _ _ _).2).trans ?_
  rcases lt_or_ge (d p (x i) y) 1 with ht|ht
  · have h1 := h p hP (x i-y)
    rw [norm_iteratedFDeriv_one] at h1
    rw [mul_assoc]
    exact ((speed hd _ _ hu).trans h1).trans (le_mul_of_one_le_right hB.le
      (envelope_near hp (by linarith [w.hn]) ht))
  have h0 : (fun t : ℝ => periodicEdge η p (x i+t • u-y)) =ᶠ[𝓝 0] fun _ => 1 := by
    have hc : Continuous fun t : ℝ => d p (x i+t • u) y :=
      (continuous_d p).comp (f := fun t : ℝ => (x i+t • u,y)) (by fun_prop)
    have h2 : 2*η < d p (x i+(0 : ℝ) • u) y := by simp only [zero_smul,add_zero]; linarith
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h2)] with t ht
    rw [← edge_sub]; exact edge_far hη ht.le
  rw [h0.deriv_eq,deriv_const',abs_zero]
  positivity

lemma factor_gradient {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) 0) (hn : ∀ i ∈ s, 0 ≤ f i 0)
    (hg : ∀ i ∈ s, |deriv (f i) 0| ≤ g i * f i 0) :
    |deriv (fun t => ∏ i ∈ s, f i t) 0| ≤ (∑ i ∈ s, g i) * ∏ i ∈ s, f i 0 := by
  rw [deriv_fun_finsetProd hf,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have h0 := Finset.prod_nonneg (s := s.erase i) (f := fun j => f j 0)
    fun j hj => hn j (Finset.mem_erase.mp hj).2
  rw [smul_eq_mul,abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left (hg i hi) h0).trans ?_
  rw [mul_left_comm,Finset.prod_erase_mul _ _ hi]

lemma one_pair_gradient (w : Window) : ∃ C : ℝ, 0 < C ∧
    ∀ {p : Period}, 4 < p.L → ∀ {β : ℝ}, 0 < β → ∀ (x y : Plane), y ∈ p.domain →
    p.fold x ≠ y → ∀ u : Plane, ‖u‖ ≤ 1 →
    |deriv (fun t : ℝ => pair w.m w.n β p (x+t • u-y)) 0| ≤
      (β * C * envelope w.n p (x-y) * Real.exp (fullSum w.m w.n p (x-y))) *
        pair w.m w.n β p (x-y) := by
  obtain ⟨C,hC,h⟩ := pair_grad w.hn w.hm
  refine ⟨C,hC,fun {p} hp {β} hb x y hy he u hu => ?_⟩
  let f := fun t : ℝ => pair w.m w.n 1 p (x+t • u-y)
  have hf := (pair_smooth hp w.hn w.hm one_pos).differentiable (by simp)
  have hd : DifferentiableAt ℝ f 0 :=
    (hf _).comp _ (show DifferentiableAt ℝ (fun t : ℝ => x+t • u-y) 0 by fun_prop)
  have hf0 : f 0 = Real.exp (-fullSum w.m w.n p (x-y)) := by
    simp only [f,zero_smul,add_zero,pair_off w.m w.n 1 hy he,neg_one_mul]
  have h0 : 0 < f 0 := hf0.symm ▸ Real.exp_pos _
  have e : (fun t : ℝ => pair w.m w.n β p (x+t • u-y)) =ᶠ[𝓝 0]
      fun t => Real.exp (β * Real.log (f t)) := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h0)] with t ht
    change 0 < f t at ht
    unfold f pair at *
    split_ifs at ht ⊢ <;> first | linarith | rw [Real.log_exp]; congr 1; ring
  have h1 := (((hd.hasDerivAt.log h0.ne').const_mul β).exp).deriv
  have h2 : |deriv f 0| ≤ C * envelope w.n p (x-y) := (speed hf _ _ hu).trans (h p hp _)
  rw [e.deriv_eq,h1,abs_mul,abs_of_pos (Real.exp_pos _),abs_mul,abs_of_pos hb,
    abs_div,abs_of_pos h0,hf0,Real.log_exp,Real.exp_neg (fullSum _ _ _ _), div_inv_eq_mul,
    pair_off _ _ _ hy he,mul_neg,neg_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hb.le) (Real.exp_pos _).le) ?_
  exact le_of_eq (by ring)

end Orient.Thin
