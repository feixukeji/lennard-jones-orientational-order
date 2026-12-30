import Orient.External
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The directional Hessian along chords and the associated dual form. -/
open Set Metric
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {K f : Vec d → ℝ}

abbrev Hess (K : Vec d → ℝ) (x v : Vec d) := fderiv ℝ (fderiv ℝ K) x v v

def gap (K : Vec d → ℝ) (x y : Vec d) :=
  K x + K y - 2 * K ((2:ℝ)⁻¹ • (x + y))

def chord (x y : Vec d) (t : ℝ) := y + t • (x - y)

lemma cont_hess (hk : ContDiff ℝ 2 K) : Continuous (fderiv ℝ (fderiv ℝ K)) :=
  (hk.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero

private lemma chord_deriv (x y : Vec d) (t : ℝ) :
    HasDerivAt (chord x y) (x - y) t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (x-y)).const_add y

lemma gap_lower (hk : ContDiff ℝ 2 K) (x y : Vec d) {m : ℝ}
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m ≤ Hess K (chord x y t) (x-y)) :
    m / 4 ≤ gap K x y := by
  let F := fun t => K (chord x y t) - m/2 * t^2
  let D := fun t => fderiv ℝ K (chord x y t) (x-y) - m*t
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have h₁ := ((hk.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (chord_deriv x y t))
    convert! h₁.sub (((hasDerivAt_id' t).pow 2).const_mul (m/2)) using 1
    norm_num [D]
    ring
  have hH (t : ℝ) : HasDerivAt D (Hess K (chord x y t) (x-y) - m) t := by
    have h₁ := (((hk.fderiv_right (m := 1) (by norm_num)).differentiable_one
      (chord x y t)).hasFDerivAt.comp_hasDerivAt t (chord_deriv x y t))
    simpa only [map_zero, add_zero, zero_add, mul_one] using!
      (h₁.clm_apply (hasDerivAt_const t (x-y))).sub ((hasDerivAt_id' t).const_mul m)
  have hcv : ConvexOn ℝ (Icc 0 1) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun t _ => (hD t).continuousAt.continuousWithinAt)
      (fun t _ => (hD t).hasDerivWithinAt) (fun t _ => (hH t).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hm t (interior_subset ht)))
  have hi := hcv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have he : chord x y 2⁻¹ = (2:ℝ)⁻¹ • (x + y) := by unfold chord; module
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, F, he,
    show chord x y 0 = y by simp [chord], show chord x y 1 = x by simp [chord]] at hi
  unfold gap
  linarith

lemma gap_pos (hk : SmoothEnergy K) {x y : Vec d} (hne : x ≠ y) : 0 < gap K x y := by
  obtain ⟨hk,a,b,ha,h⟩ := hk
  exact lt_of_lt_of_le (div_pos (mul_pos ha (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)))
    (by norm_num)) (gap_lower hk x y fun t _ => (h _ _).1)

/-- The two arguments allow the mean value points for the gradient and
the Hessian to be different. On the diagonal this is the exact dual form. -/
theorem dual_form (hk : SmoothEnergy K) (hf : ContDiff ℝ 1 f)
    {g : Vec d → ℝ} (hg : ∀ x v, (fderiv ℝ f x v)^2 ≤ g x * Hess K x v)
    (pg : ∀ x, 0 ≤ g x) :
    ∃ G : Vec d × Vec d → ℝ, Continuous G ∧ (∀ x, G (x,x) ≤ g x) ∧
      ∀ x y v, (fderiv ℝ f x v)^2 ≤ G (x,y) * Hess K y v := by
  obtain ⟨hk,a,b,ha,h⟩ := hk
  let F := fun (z : Vec d × Vec d) (v : Vec d) =>
    (fderiv ℝ f z.1 v)^2 / max a (Hess K z.2 v)
  have hc : Continuous (Function.uncurry F) := by
    have h₁ := hf.continuous_fderiv one_ne_zero
    have h₂ := cont_hess hk
    unfold Function.uncurry F Hess
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro z
    exact (lt_max_of_lt_left ha).ne'
  let C : Set (Vec d) := closedBall 0 1
  have hC : IsCompact C := isCompact_closedBall _ _
  let G := fun z => sSup (F z '' C)
  refine ⟨G, hC.continuous_sSup (f := F) hc, ?_, ?_⟩
  · intro x
    refine csSup_le ⟨_, 0, mem_closedBall_self (by norm_num), rfl⟩ ?_
    rintro _ ⟨v, _, rfl⟩
    exact (div_le_iff₀ (lt_max_of_lt_left ha)).mpr <|
      (hg x v).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (pg x))
  intro x y v
  by_cases hv : v = 0
  · simp [hv, Hess]
  let u := ‖v‖⁻¹ • v
  have hnu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hu : u ∈ C := mem_closedBall_zero_iff.mpr hnu.le
  have hle : F (x,y) u ≤ G (x,y) := le_csSup
    (hC.bddAbove_image (hc.comp (.prodMk_right (x,y))).continuousOn) (mem_image_of_mem _ hu)
  have ha' : a ≤ Hess K y u := by simpa [hnu, Hess] using (h y u).1
  simp only [F, max_eq_right ha'] at hle
  have he := (div_le_iff₀ (ha.trans_le ha')).mp hle
  have hvu : v = ‖v‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
  calc
    _ = (fderiv ℝ f x (‖v‖ • u))^2 := by rw [← hvu]
    _ ≤ G (x,y) * Hess K y (‖v‖ • u) := by
      simp only [Hess, map_smul, smul_apply, smul_eq_mul]
      unfold Hess at he
      nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ‖v‖)]
    _ = _ := by rw [← hvu]

lemma chord_bound (hk : SmoothEnergy K) (hf : ContDiff ℝ 1 f)
    {G : Vec d × Vec d → ℝ}
    (hd : ∀ x y v, (fderiv ℝ f x v)^2 ≤ G (x,y) * Hess K y v)
    (x y : Vec d) :
    ∃ z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, ∀ t : ℝ,
      t * (f x - f y) ≤ gap K x y + t^2 * max 0 (G (chord x y z.1, chord x y z.2)) := by
  obtain ⟨hk,a,b,ha,h⟩ := hk
  let H := fun s => Hess K (chord x y s) (x-y)
  have hc : Continuous H := by
    have := cont_hess hk
    unfold H Hess chord
    fun_prop
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (f ∘ chord x y)
    (fun t => fderiv ℝ f (chord x y t) (x-y)) zero_lt_one
    (hf.continuous.comp (show Continuous (chord x y) by unfold chord; fun_prop)).continuousOn
    (fun t _ => (hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt t (chord_deriv x y t))
  simp only [Function.comp_apply, show chord x y 1 = x by simp [chord],
    show chord x y 0 = y by simp [chord], sub_zero, div_one] at he
  refine ⟨(r,s), ⟨Ioo_subset_Icc_self hr, hs⟩, fun t => ?_⟩
  have h₁ : H s / 4 ≤ gap K x y := gap_lower hk x y (fun u hu => hmin hu)
  have h₂ : (f x - f y)^2 ≤ G (chord x y r, chord x y s) * H s := by
    rw [← he]
    exact hd _ _ _
  let M := max 0 (G (chord x y r, chord x y s))
  have hn : 0 ≤ H s := (mul_nonneg ha.le (sq_nonneg _)).trans (h _ _).1
  have hp : 0 ≤ M := le_max_left _ _
  have h₃ : (t * (f x - f y))^2 ≤ t^2 * M * H s := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)) (sq_nonneg _)
  have h₄ : t * (f x - f y) ≤ H s / 4 + t^2 * M := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h₃, sq_nonneg (H s / 4 - t^2 * M)]
  exact h₄.trans (by gcongr)

end Orient.Couple
