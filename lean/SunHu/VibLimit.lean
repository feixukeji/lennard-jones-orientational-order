import SunHu.Pressure
import SunHu.Mass
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! §B.4. Thermodynamic limit on a spacing interval. A uniform bound on
the second derivatives on the enlarged interval controls derivatives of
the limit via difference quotients. -/
open Filter Set Topology Real
noncomputable section
namespace SunHu.Vib

/-- C¹,¹ norm in the maximum convention, with ordinary derivatives also
at endpoints if the spacing set is closed. -/
structure Regular (S : Set ℝ) (C : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ C
  diff : ∀ x ∈ S, DifferentiableAt ℝ f x
  value : ∀ x ∈ S, |f x| ≤ C
  slope : ∀ x ∈ S, |deriv f x| ≤ C
  lip : ∀ x ∈ S, ∀ y ∈ S, |deriv f x - deriv f y| ≤ C*|x-y|

variable {S T : Set ℝ} {C D : ℝ} {f g : ℝ → ℝ}

theorem Regular.restrict (r : Regular S C f) (sub : T ⊆ S) :
    Regular T C f :=
  ⟨r.nonneg,fun x h => r.diff x (sub h),fun x h => r.value x (sub h),
    fun x h => r.slope x (sub h),fun x h y k => r.lip x (sub h) y (sub k)⟩

theorem Regular.plus (a : Regular S C f) (b : Regular S D g) :
    Regular S (C+D) (f+g) := by
  refine ⟨add_nonneg a.nonneg b.nonneg,fun x h => (a.diff x h).add (b.diff x h),
    fun x h => (abs_add_le _ _).trans (add_le_add (a.value x h) (b.value x h)),?_,?_⟩
  · intro x hx
    rw [deriv_add (a.diff x hx) (b.diff x hx)]
    exact (abs_add_le _ _).trans (add_le_add (a.slope x hx) (b.slope x hx))
  · intro x hx y hy
    rw [deriv_add (a.diff x hx) (b.diff x hx),deriv_add (a.diff y hy) (b.diff y hy),
      add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a.lip x hx y hy) (b.lip x hx y hy))

theorem Regular.lip_value (a : Regular S C f) (conv : Convex ℝ S)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ C*|x-y| := by
  simpa only [Real.norm_eq_abs] using conv.norm_image_sub_le_of_norm_deriv_le
    a.diff (fun z h => by rw [Real.norm_eq_abs];exact a.slope z h) hy hx

theorem Regular.of_second (conv : Convex ℝ S) (nn : 0 ≤ C)
    (d : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (d' : ∀ x ∈ S, DifferentiableAt ℝ (deriv f) x)
    (v : ∀ x ∈ S, |f x| ≤ C) (s : ∀ x ∈ S, |deriv f x| ≤ C)
    (second : ∀ x ∈ S, |deriv (deriv f) x| ≤ C) : Regular S C f := by
  refine ⟨nn,d,v,s,?_⟩
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using conv.norm_image_sub_le_of_norm_deriv_le
    d' (fun z h => by rw [Real.norm_eq_abs]; exact second z h) hy hx

/-- The gradient estimate used both for taking limits and for adding walls. -/
theorem Regular.compare (a : Regular S C f) (b : Regular S C g)
    {x u ε : ℝ} (p : 0 < u) (fit : Icc x (x+u) ⊆ S)
    (val : ∀ y ∈ S, |f y-g y| ≤ ε) :
    |deriv f x-deriv g x| ≤ 2*C*u + 2*ε/u := by
  have hx := fit (left_mem_Icc.mpr (by linarith : x ≤ x+u))
  apply Mass.difference_quotient p a.nonneg
    (fun y h => a.diff y (fit h)) (fun y h => b.diff y (fit h)) (fun y h => val y (fit h))
  · intro y hy
    simpa only [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hy.1)] using a.lip x hx y (fit hy)
  · intro y hy
    simpa only [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hy.1)] using b.lip x hx y (fit hy)

def limit (F : ℕ → ℝ → ℝ) (x : ℝ) := limUnder atTop (fun i => F i x)

variable {F : ℕ → ℝ → ℝ}

theorem uniform_limit (h : UniformCauchySeqOn F atTop S) :
    TendstoUniformlyOn F (limit F) atTop S :=
  h.tendstoUniformlyOn_of_tendsto (fun _ a =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchySeq a)))

/-- A right-sided buffer suffices for the difference quotients. -/
theorem slope_cauchy (reg : ∀ᶠ n in atTop, Regular S C (F n))
    (cauchy : UniformCauchySeqOn F atTop S) {d : ℝ} (pos : 0 < d)
    (room : ∀ x ∈ T, Icc x (x+d) ⊆ S) :
    UniformCauchySeqOn (deriv ∘ F) atTop T := by
  obtain ⟨_,a⟩ := reg.exists
  have c := a.nonneg
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  let u := min d (ε/(8*(C+1)))
  have hu : 0 < u := lt_min pos (by positivity)
  have sm : 2*C*u ≤ ε/4 := by
    have t := (le_div_iff₀ (by positivity : 0 < 8*(C+1))).mp
      (show u ≤ ε/(8*(C+1)) from min_le_right _ _)
    linarith
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp cauchy (ε*u/8) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp reg
  refine ⟨max N M,?_⟩
  intro i hi j hj x hx
  have v (y) (hy : y ∈ S) : |F i y-F j y| ≤ ε*u/8 := by
    rw [←Real.dist_eq]
    exact (hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj) y hy).le
  have sub : Icc x (x+u) ⊆ S :=
    Subset.trans (Icc_subset_Icc_right (add_le_add_right (min_le_left _ _) x)) (room x hx)
  rw [Real.dist_eq]
  apply ((hM i ((le_max_right _ _).trans hi)).compare
    (hM j ((le_max_right _ _).trans hj)) hu sub v).trans_lt
  rw [show 2*(ε*u/8)/u = ε/4 by field_simp; norm_num]
  linarith

theorem close_limit (reg : ∀ᶠ n in atTop, Regular S C (F n))
    (cauchy : UniformCauchySeqOn F atTop S) {d : ℝ} (pos : 0 < d)
    (room : ∀ x ∈ T, Icc x (x+d) ⊆ S) (op : IsOpen T) :
    Regular T C (limit F) ∧ TendstoUniformlyOn F (limit F) atTop S ∧
      TendstoUniformlyOn (deriv ∘ F) (deriv (limit F)) atTop T := by
  have sub : T ⊆ S := fun x hx => room x hx (left_mem_Icc.mpr (by linarith))
  have t := uniform_limit cauchy
  have g := uniform_limit (slope_cauchy reg cauchy pos room)
  have h (x) (hx : x ∈ T) : HasDerivAt (limit F) (limit (deriv ∘ F) x) x :=
    hasDerivAt_of_tendstoUniformlyOn op g
      (reg.mono fun _ r _ y => (r.diff _ (sub y)).hasDerivAt)
      (fun _ y => t.tendsto_at (sub y)) hx
  have k := g.congr_right (g:=deriv (limit F)) (fun x hx => (h x hx).deriv.symm)
  refine ⟨⟨reg.exists.choose_spec.nonneg,fun x hx => (h x hx).differentiableAt,?_,?_,?_⟩,t,k⟩
  · intro x hx
    exact le_of_tendsto (t.tendsto_at (sub hx)).abs (reg.mono fun _ r => r.value _ (sub hx))
  · intro x hx
    exact le_of_tendsto (k.tendsto_at hx).abs (reg.mono fun _ r => r.slope _ (sub hx))
  · intro x hx y hy
    exact le_of_tendsto ((k.tendsto_at hx).sub (k.tendsto_at hy)).abs
      (reg.mono fun _ r => r.lip _ (sub hx) _ (sub hy))

end SunHu.Vib

