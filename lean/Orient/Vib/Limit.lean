import Orient.Design.Plane
import Orient.Records

/-! Appendix B: passing from finite volumes to the thermodynamic branch.
Only values are needed in the volume comparison. -/
noncomputable section
open Set Filter Topology LJ LJ.Exp
namespace Orient.Vib

def error (A : ℝ) (M : ℕ) := A*(1+Real.log M)/(M:ℝ)^2

lemma error_zero (A : ℝ) : Tendsto (error A) atTop (𝓝 0) := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  have a : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop t
  have b : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp t
  have c := (((a.add b).mul a).const_mul A)
  unfold error
  simpa only [zero_add,zero_mul,mul_zero,← add_div,div_mul_div_comm,mul_one,pow_two,
    ← mul_div_assoc,div_div] using c

def TraceBound (f : ℕ → ℝ) (A : ℝ) (M : ℕ) :=
  ∀ L ≥ M, |f L-f M| ≤ error A M

lemma mass_limit {f : ℕ → ℝ} {A : ℝ} (h : ∀ᶠ M in atTop, TraceBound f A M) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  have c : CauchySeq f := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨M,hM,hε⟩ := (h.and ((error_zero A).eventually (gt_mem_nhds he))).exists
    exact ⟨M,fun L hL => by rw [Real.dist_eq]; exact (hM L hL).trans_lt hε⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete c
  rw [hy.limUnder_eq]
  exact hy

lemma limit_error {f : ℕ → ℝ} {A : ℝ} {M : ℕ} (h : TraceBound f A M)
    (t : Tendsto f atTop (𝓝 (limUnder atTop f))) :
    |limUnder atTop f - f M| ≤ error A M :=
  le_of_tendsto (t.sub_const _).abs ((eventually_ge_atTop M).mono h)

structure SmoothOn (f : ℝ → ℝ) (J : Set ℝ) (B : ℝ) : Prop where
  diff : ∀ x ∈ J, DifferentiableAt ℝ f x
  bound : ∀ x ∈ J, |f x| + |deriv f x| ≤ B
  lip : ∀ x ∈ J, ∀ y ∈ J, |deriv f x-deriv f y| ≤ B*|x-y|

variable {J : Set ℝ} {B x y : ℝ} {f g : ℝ → ℝ}

lemma SmoothOn.slope (h : SmoothOn f J B) (j : Convex ℝ J) (b : 0 ≤ B)
    (hx : x ∈ J) (hy : y ∈ J) (ne : y ≠ x) :
    |(f y-f x)/(y-x) - deriv f x| ≤ B*|y-x| := by
  have d {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) (lt : u < v) :
      ∃ z ∈ Ioo u v, deriv f z = (f v-f u)/(v-u) := by
    have sub := (convex_iff_ordConnected.mp j).out hu hv
    exact exists_deriv_eq_slope f lt
      (fun z hz => (h.diff z (sub hz)).continuousAt.continuousWithinAt)
      (fun z hz => (h.diff z (sub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
  rcases ne.lt_or_gt with a|a
  · obtain ⟨z,hz,w⟩ := d hy hx a
    rw [← neg_div_neg_eq,neg_sub,neg_sub,← w]
    have v := h.lip z ((convex_iff_ordConnected.mp j).out hy hx (Ioo_subset_Icc_self hz)) x hx
    exact v.trans (mul_le_mul_of_nonneg_left (by
      rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr a)]; linarith [hz.1]) b)
  obtain ⟨z,hz,w⟩ := d hx hy a
  rw [← w]
  have v := h.lip z ((convex_iff_ordConnected.mp j).out hx hy (Ioo_subset_Icc_self hz)) x hx
  exact v.trans (mul_le_mul_of_nonneg_left (by
    rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr a)]; linarith [hz.2]) b)

/-- The step is the square root of the error in the values. -/
lemma wall_difference (j : Convex ℝ J) (b : 0 ≤ B)
    (u : SmoothOn f J B) (v : SmoothOn g J B)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hx : x ∈ J) (hy : x+s ∈ J)
    (small : ∀ z ∈ J, |f z-g z| ≤ B*s^2) :
    |f x-g x| + |deriv f x-deriv g x| ≤ 5*B*s := by
  have a := u.slope j b hx hy (by linarith)
  have d := v.slope j b hx hy (by linarith)
  rw [add_sub_cancel_left,abs_of_pos hs] at a d
  have t : |(f (x+s)-f x)/s - (g (x+s)-g x)/s| ≤ 2*B*s := by
    rw [← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,
      show f (x+s)-f x-(g (x+s)-g x) = (f (x+s)-g (x+s))-(f x-g x) by ring]
    refine (abs_sub _ _).trans ?_
    linarith [small _ hy,small _ hx]
  have q : |deriv f x-deriv g x| ≤ 4*B*s := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp a,abs_le.mp d,abs_le.mp t]
  linarith [small _ hx,mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith) b]

variable {F : ℕ → ℝ → ℝ}

lemma limit_smooth (j : Convex ℝ J) (op : IsOpen J) (b : 0 ≤ B)
    (h : ∀ᶠ n in atTop, SmoothOn (F n) J B)
    (t : ∀ x ∈ J, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    SmoothOn f J B ∧ ∀ x ∈ J, Tendsto (fun n => deriv (F n) x) atTop (𝓝 (deriv f x)) := by
  have der (x) (hx : x ∈ J) :
      Tendsto (fun n => deriv (F n) x) atTop (𝓝 (deriv f x)) ∧ DifferentiableAt ℝ f x := by
    have m : ∀ᶠ s in 𝓝 (0:ℝ), x+s ∈ J :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (op.eventually_mem (by simpa using hx : x+(0:ℝ) ∈ J))
    have w (n) (hn : SmoothOn (F n) J B) (s : ℝ) (hs : x+s ∈ J) (ne : s ≠ 0) :
        |(F n (x+s)-F n x)/s - deriv (F n) x| ≤ B*|s| := by
      simpa only [add_sub_cancel_left] using hn.slope j b hx hs (by simpa using ne)
    have d : Tendsto (fun n => deriv (F n) x) atTop (𝓝 (deriv f x)) := by
      have u := Concrete.derivative_limit (fun n s => F n (x+s)) (fun s => f (x+s))
        (m.mono (fun s hs => t _ hs)) B (by
          filter_upwards [m.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ne
          filter_upwards [h] with n hn
          simpa only [deriv_comp_const_add,add_zero] using w n hn s hs ne)
      simpa only [deriv_comp_const_add,add_zero] using u
    refine ⟨d,HasDerivAt.differentiableAt (f' := deriv f x) ?_⟩
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_dist_tendsto_zero]
    have a : Tendsto (fun s : ℝ => B*|s|) (𝓝[≠] 0) (𝓝 0) := by
      have n : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using n.abs.const_mul B
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ a
    filter_upwards [m.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ne
    have l := ((((t _ hs).sub (t _ hx)).div_const s).sub d).abs
    rw [Real.dist_eq,smul_eq_mul,← div_eq_inv_mul]
    exact le_of_tendsto l (h.mono fun n hn => w n hn s hs ne)
  refine ⟨⟨fun x hx => (der x hx).2,?_,?_⟩,fun x hx => (der x hx).1⟩
  · intro x hx
    exact le_of_tendsto ((t x hx).abs.add (der x hx).1.abs) (h.mono fun _ u => u.bound x hx)
  · intro x hx y hy
    exact le_of_tendsto ((der x hx).1.sub (der y hy).1).abs (h.mono fun _ u => u.lip x hx y hy)

end Orient.Vib
