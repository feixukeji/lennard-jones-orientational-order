import SunHu.VibPressure
import SunHu.VibTrace

/-! §B.3–B.4. Limit of the complete thermal free energy. The assumptions
are stated before mass integration at the level of discrepancies on
individual groups. A mass parameter is allowed to tend to zero at a
different speed on the two graphs. -/
open Real Set Filter Topology Finset
noncomputable section
namespace SunHu.Vib

/-- Group trace controls, per site or extensive according to the
normalization of f. Group radii and weights are fixed as mass varies.
The trace field may be computed using a different coupling for each
group at each mass. -/
structure GroupComparison (f : ℝ → ℝ) (a B : ℝ) : Prop where
  gaussian : Tendsto f atTop (𝓝 0)
  estimates : ∃ (n : ℕ) (r w : Fin n → ℝ) (T : Fin n → ℝ → ℝ),
    (∀ i, 1 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ B ∧
      ∀ m ≥ a, HasDerivAt f (-(m*∑ i, T i m)) m ∧
      ∀ i, |m * T i m| ≤ w i * (r i * traceKernel (r i) (r i*m))

theorem GroupComparison.bound {f : ℝ → ℝ} {a B : ℝ} (t : GroupComparison f a B)
    (p : 0 < a) : |f a| ≤ 32*B := by
  obtain ⟨n,r,w,T,s,c,k,h⟩ := t.estimates
  apply le_trans _ (mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 32 by norm_num))
  apply trace_groups r w s c p (fun m u => (h m u).1.differentiableAt) _ t.gaussian
  intro m u
  rw [(h m u).1.deriv,abs_neg,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h m u).2 i)

/-- Suppress the logarithm by the mass factor before integrating
the low frequencies of the larger torus. -/
theorem small_mass {M x : ℝ} (b : 1 ≤ M) (p : 0 < x) (k : x ≤ 1/M) :
    x*(1+log (1/x)) ≤ (1+log M)/M := by
  have a := one_pos.trans_le b
  have l := log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos p a))
  rw [one_div,log_inv,log_mul p.ne' a.ne'] at l
  have t := mul_le_mul_of_nonneg_left l p.le
  rw [mul_sub,mul_one,show x*(x*M)⁻¹ = 1/M by field_simp] at t
  rw [one_div,log_inv,add_div]
  have h := mul_le_mul_of_nonneg_right k (log_nonneg b)
  rw [one_div,←div_eq_inv_mul] at h
  linarith

/-- Uniform upper bound for the contribution between inverse
periods 1/L and 1/M. -/
theorem truncate {M L C : ℝ} (b : 1 ≤ M) (k : M ≤ L) (c : 0 ≤ C)
    (f : ℝ → ℝ) (d : ∀ m ∈ Icc (1/L) (1/M), DifferentiableAt ℝ f m)
    (v : ∀ m ∈ Icc (1/L) (1/M), |deriv f m| ≤ C*(m*(1+log (1/m)))) :
    |f (1/L) - f (1/M)| ≤ C*(1+log M)/M^2 := by
  have p := one_pos.trans_le b
  have q := p.trans_le k
  have r := one_div_le_one_div_of_le p k
  have e : ∀ m ∈ Icc (1/L) (1/M), ‖deriv f m‖ ≤ C*((1+log M)/M) := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (v x hx).trans (mul_le_mul_of_nonneg_left
      (small_mass b ((one_div_pos.mpr q).trans_le hx.1) hx.2) c)
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le d e
    (right_mem_Icc.mpr r) (left_mem_Icc.mpr r)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm (1/L),abs_of_nonneg (sub_nonneg.mpr r)] at h
  apply h.trans
  have pos := log_nonneg b
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_pos.mpr q).le)
    (show 0 ≤ C*((1+log M)/M) by positivity)).trans
  exact le_of_eq (by field_simp)

def massError (C : ℝ) (M : ℕ) := 33*C*(1+log M)/(M:ℝ)^2

theorem massError_vanishes (C : ℝ) : Tendsto (massError C) atTop (𝓝 0) := by
  have l := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2 by norm_num)).tendsto_div_nhds_zero
  simp_rw [Real.rpow_two] at l
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_pow_atTop (n:=2) (by norm_num))).add l
  have v := (h.const_mul (33*C)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold massError
  simpa only [Function.comp_def,←add_div,←mul_div_assoc,add_zero,mul_zero] using v

/-- G L ℓ m is the log integral per site at mass m. -/
def profile (G : ℕ → ℝ → ℝ → ℝ) (L : ℕ) (x : ℝ) := G L x (1/L)

structure Torus (G : ℕ → ℝ → ℝ → ℝ) (S : Set ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  comparisons : ∀ᶠ M : ℕ in atTop, ∀ L ≥ M, ∀ x ∈ S,
    GroupComparison (fun m => G M x m-G L x m) (1/M) (C/(M:ℝ)^2) ∧
      ∀ m ∈ Icc (1/(L:ℝ)) (1/M), DifferentiableAt ℝ (G L x) m ∧
        |deriv (G L x) m| ≤ C*(m*(1+log (1/m)))

variable {G : ℕ → ℝ → ℝ → ℝ} {S T : Set ℝ} {C : ℝ}

theorem Torus.finite (h : Torus G S C) :
    ∀ᶠ M : ℕ in atTop, ∀ L ≥ M, ∀ x ∈ S,
      |profile G M x-profile G L x| ≤ massError C M := by
  filter_upwards [h.comparisons,eventually_ge_atTop 1] with M k m L l x u
  have a : (1:ℝ) ≤ M := by exact_mod_cast m
  have p := one_pos.trans_le a
  have q : (M:ℝ) ≤ L := by exact_mod_cast l
  obtain ⟨k,g⟩ := k L l x u
  have t := truncate a q h.nonneg (G L x) (fun y e => (g _ e).1) (fun y e => (g _ e).2)
  rw [abs_sub_comm] at t
  apply (abs_sub_le _ (G L x (1/M)) _).trans
  apply (add_le_add (k.bound (one_div_pos.mpr p)) t).trans
  rw [massError,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [mul_nonneg h.nonneg (log_nonneg a)]

theorem Torus.cauchy (h : Torus G S C) : UniformCauchySeqOn (profile G) atTop S := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε e
  obtain ⟨N,a⟩ := eventually_atTop.mp
    (h.finite.and ((massError_vanishes C).eventually (gt_mem_nhds e)))
  refine ⟨N,?_⟩
  intro i hi j hj x hx
  rw [Real.dist_eq]
  rcases le_total i j with z|z
  · exact ((a i hi).1 _ z _ hx).trans_lt (a i hi).2
  · rw [abs_sub_comm]
    exact ((a j hj).1 _ z _ hx).trans_lt (a j hj).2

theorem Torus.converges (h : Torus G S C) :
    TendstoUniformlyOn (profile G) (limit (profile G)) atTop S := uniform_limit h.cauchy

theorem Torus.error (h : Torus G S C) :
    ∀ᶠ M : ℕ in atTop, ∀ x ∈ S, |profile G M x-limit (profile G) x| ≤ massError C M := by
  filter_upwards [h.finite] with M k x u
  apply le_of_tendsto ((h.converges.tendsto_at u).const_sub (profile G M x)).abs
  filter_upwards [eventually_ge_atTop M] with L e using k L e x u

theorem Torus.derivatives {d : ℝ} (h : Torus G S C) (reg : ∀ᶠ M in atTop, Regular S C (profile G M))
    (pos : 0 < d) (room : ∀ x ∈ T, Icc x (x+d) ⊆ S) (op : IsOpen T) :
    Regular T C (limit (profile G)) ∧
      TendstoUniformlyOn (deriv ∘ (profile G)) (deriv (limit (profile G))) atTop T := by
  obtain ⟨a,_,b⟩ := close_limit reg h.cauchy pos room op
  exact ⟨a,b⟩

end SunHu.Vib

