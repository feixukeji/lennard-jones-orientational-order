import SunHu.Scales

/-! The corrected spacing and the bulk cancellation. The contribution
of the derivative of F is half the linear response to area. -/
open Real Filter Topology Set
noncomputable section
namespace SunHu.Powers

variable (p : Powers)
def modulus (l : ℝ) := p.n/2*p.slope l
def correction (F : ℝ → ℝ) (t : ℝ) :=
  F (p.ell t) - p.ell t * deriv F (p.ell t)/2
def balance (β μ : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  β*(μ - p.chem t) - log β + p.correction F t

theorem modulus_pos {l : ℝ} (hl : 1 < l) : 0 < p.modulus l :=
  mul_pos (by linarith [p.hn]) ((p.slope_nonneg le_rfl).trans_lt
    (p.slope_strict (by simp) hl.le hl))

theorem growth {l x y : ℝ} (hl : 1 < l) (hx : l ≤ x) (hxy : x ≤ y) :
    p.modulus l * (y-x) ≤ p.chem y - p.chem x := by
  have x1 := hl.le.trans hx
  have y1 := x1.trans hxy
  have d := mul_le_mul_of_nonneg_left (p.slope_strict.monotoneOn x1 y1 hxy)
    (show 0 ≤ p.n/2*y by have := p.n_pos; have := zero_le_one.trans y1; positivity)
  have c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (p.slope_strict.monotoneOn hl.le x1 hx)
      (show 0 ≤ p.n/2 by linarith [p.hn])) (sub_nonneg.mpr hxy)
  unfold modulus chem g
  linarith [p.lat_mono x1 y1 hxy]

theorem growth_abs {l x y : ℝ} (hl : 1 < l) (hx : l ≤ x) (hy : l ≤ y) :
    p.modulus l * |x-y| ≤ |p.chem x - p.chem y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (p.growth hl hy h).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
    exact (p.growth hl hx h).trans (le_abs_self _)

theorem ell_lip {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |p.ell x - p.ell y| ≤ p.a * p.n⁻¹ * |x-y| := by
  let d := fun t : ℝ => p.a * (-p.n⁻¹*t^(-p.n⁻¹-1))
  have h (t : ℝ) (ht : t ∈ Ici (1:ℝ)) : HasDerivAt p.ell (d t) t :=
    (hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le (show 1 ≤ t from ht)).ne')).const_mul p.a
  have u := p.n_pos
  have v := p.a_pos
  have bound (t : ℝ) (ht : t ∈ Ici (1:ℝ)) : ‖d t‖ ≤ p.a * p.n⁻¹ := by
    have a := zero_lt_one.trans_le (show 1 ≤ t from ht)
    have b : t^(-p.n⁻¹-1) ≤ (1:ℝ) :=
      rpow_le_one_of_one_le_of_nonpos ht (by linarith [inv_pos.mpr u])
    dsimp [d]
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos v,
      abs_of_pos (inv_pos.mpr u),abs_of_pos (rpow_pos_of_pos a _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (inv_pos.mpr u).le b) v.le
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h t ht).hasDerivWithinAt) bound hy hx

variable {l u C β μ : ℝ} {F G : ℝ → ℝ}

def RegularCorrection (l u C : ℝ) (F : ℝ → ℝ) :=
  ContinuousOn (p.correction F) (Icc l u) ∧
  (∀ x ∈ Icc l u, |p.correction F x| ≤ C) ∧
  ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, |p.correction F x - p.correction F y| ≤ C*|x-y|

theorem compression (hl : 1 < l) (hb : 0 < β) (reg : p.RegularCorrection l u C F)
    (x y : ℝ) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (xy : x ≤ y) :
    (β*p.modulus l-C)*(y-x) ≤ p.balance β μ F x - p.balance β μ F y := by
  have a := mul_le_mul_of_nonneg_left (p.growth hl hx.1 xy) hb.le
  have b := reg.2.2 y hy x hx
  rw [abs_of_nonneg (sub_nonneg.mpr xy)] at b
  unfold balance
  linarith [(abs_le.mp b).2]

theorem root (hl : 1 < l) (hu : l ≤ u) (hb : 0 < β) (reg : p.RegularCorrection l u C F)
    (big : C < β*p.modulus l)
    (low : C + log β ≤ β*(μ-p.chem l)) (high : C - log β ≤ β*(p.chem u-μ)) :
    ∃! t, t ∈ Icc l u ∧ p.balance β μ F t = 0 := by
  have h : ContinuousOn (p.balance β μ F) (Icc l u) :=
    (continuousOn_const.mul (continuousOn_const.sub
      (p.chem_continuous.mono (fun _ a => hl.le.trans a.1)))).sub
        continuousOn_const |>.add reg.1
  have hl' := abs_le.mp (reg.2.1 l (left_mem_Icc.mpr hu))
  have hu' := abs_le.mp (reg.2.1 u (right_mem_Icc.mpr hu))
  have a : StrictAntiOn (p.balance β μ F) (Icc l u) := by
    intro x hx y hy e
    exact sub_pos.mp ((mul_pos (sub_pos.mpr big) (sub_pos.mpr e)).trans_le
      (p.compression hl hb reg _ _ hx hy e.le))
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' hu h
    (show (0:ℝ) ∈ Icc _ _ from ⟨by unfold balance; linarith,by unfold balance; linarith⟩)
  exact ⟨t,⟨ht,eq⟩,fun _ h' => a.injOn h'.1 ht (h'.2.trans eq.symm)⟩




theorem interval_roots {lo hi : ℝ} (h : p.e < lo) (ord : lo ≤ hi) (C : ℝ) :
    ∃ l u, 1 < l ∧ l ≤ u ∧
    ∀ᶠ b : ℝ in atTop, ∀ m ∈ Icc lo hi, ∀ F, p.RegularCorrection l u C F →
      ∃! t, t ∈ Icc l u ∧ p.balance b m F t = 0 := by
  obtain ⟨l,⟨hl,e⟩,_⟩ := p.reference_unique (μ:=(p.e+lo)/2) (by linarith)
  obtain ⟨u,⟨hu,f⟩,_⟩ := p.reference_unique (μ:=hi+1) (by linarith)
  have le : l ≤ u := by
    by_contra! a
    linarith [p.chem_strict hu.le hl.le a]
  refine ⟨l,u,hl,le,?_⟩
  have hp := p.modulus_pos hl
  filter_upwards [Scale.small_log C 1 (lo-p.chem l) (by linarith),
    Scale.small_log C (-1) (p.chem u-hi) (by linarith),
    eventually_gt_atTop (C/p.modulus l),eventually_gt_atTop 0] with b a d g hb m hm F r
  apply p.root hl le hb r ((div_lt_iff₀ hp).mp g)
  · linarith [mul_le_mul_of_nonneg_left hm.1 hb.le]
  · linarith [mul_le_mul_of_nonneg_left hm.2 hb.le]

theorem root_distance {x y : ℝ} (hl : 1 < l) (hb : 0 < β)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (reg : p.RegularCorrection l u C F)
    (eq : p.balance β μ F x = 0) (eq' : p.balance β μ G y = 0) :
    (β*p.modulus l-C)*|x-y| ≤ |p.correction F y - p.correction G y| := by
  have a := p.growth_abs hl hx.1 hy.1
  have b : β*(p.chem x-p.chem y) = p.correction F x - p.correction G y := by
    unfold balance at eq eq'
    linarith
  have f := congrArg abs b
  rw [abs_mul,abs_of_pos hb] at f
  linarith [mul_le_mul_of_nonneg_left a hb.le, reg.2.2 x hx y hy,
    abs_sub_le (p.correction F x) (p.correction F y) (p.correction G y)]

theorem reference_distance {x : ℝ} (hl : 1 < l) (hb : 1 ≤ β)
    (hx : x ∈ Icc l u) (hm : p.e < μ) (hy : l ≤ p.reference μ)
    (reg : p.RegularCorrection l u C F) (eq : p.balance β μ F x = 0) :
    |p.ell x - p.spacing μ| ≤ p.a*p.n⁻¹*((C+log β)/(β*p.modulus l)) := by
  have hb' := zero_lt_one.trans_le hb
  have hm' := p.modulus_pos hl
  apply (p.ell_lip (hl.le.trans hx.1) (hl.le.trans hy)).trans
  apply mul_le_mul_of_nonneg_left _ (by have := p.a_pos; have := p.n_pos; positivity)
  rw [le_div_iff₀ (by positivity)]
  have d := mul_le_mul_of_nonneg_left (p.growth_abs hl hx.1 hy) hb'.le
  rw [(p.reference_spec hm).2,←abs_of_pos hb',←abs_mul] at d
  have e : β*(p.chem x-μ) = p.correction F x - log β := by unfold balance at eq; linarith
  rw [abs_of_pos hb',e] at d
  have b := abs_sub (p.correction F x) (log β)
  rw [abs_of_nonneg (log_nonneg hb)] at b
  linarith [reg.2.1 x hx]

/-- Cancellation in §5.3 before the stationary equation is imposed.
X is the total number of atoms and E the energy at the mean. -/
theorem bulk (β μ t X k M E A : ℝ) (F : ℝ → ℝ) :
    let s := p.ell t * deriv F (p.ell t)/2
    β*μ*X - β*E + (X-k)*(F (p.ell t)-log β) + s*(A-(X-k)) -
        M^2*(β*(μ-p.lat t)+F (p.ell t)-log β) =
      -β*(E-p.chem t*X+p.g t*M^2) + p.balance β μ F t*(X-M^2) +
        s*(A-M^2) + k*(log β-F (p.ell t)+s) := by
  dsimp [balance,correction,chem]
  ring

end SunHu.Powers

