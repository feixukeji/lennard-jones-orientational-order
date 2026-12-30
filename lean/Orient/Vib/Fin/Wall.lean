import Orient.Vib.Trace

/-! Quadratic continuation of the actual radial wall at a point `c < 1`.
The singular expression is used only on the open interval below one. -/
noncomputable section
open Filter Set Topology Real
namespace Orient.Vib.FinVol.Radial

def raw (x : ℝ) := expNegInvGlue ((x-1/2)/3) / (1-x)^8

def cut (c x : ℝ) :=
  if x ≤ c then raw x else
    raw c + deriv raw c*(x-c) + deriv (deriv raw) c / 2 * (x-c)^2

def force (c x : ℝ) :=
  if x ≤ c then deriv raw x else deriv raw c + deriv (deriv raw) c*(x-c)

variable {x c : ℝ}

lemma flat (hx : x ≤ 1/2) : raw x = 0 := by
  rw [raw,expNegInvGlue.zero_of_nonpos (by linarith),zero_div]

lemma formula (hx : 1/2 < x) :
    raw x = exp (-3/(x-1/2))/(1-x)^8 := by
  rw [raw,expNegInvGlue,ite_eq_right (by linarith)]
  congr 2
  rw [inv_div,neg_div]

lemma smooth_raw : ContDiffOn ℝ 2 raw (Iio 1) := by
  apply ContDiffOn.div _ _ _
  · exact (expNegInvGlue.contDiff (n := 2)).comp
      ((contDiff_id.sub contDiff_const).div_const (3:ℝ)) |>.contDiffOn
  · fun_prop
  intro y hy
  exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hy))

lemma first (hx : x < 1) : HasDerivAt raw (deriv raw x) x :=
  ((smooth_raw.contDiffAt (Iio_mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt

lemma smooth_first : ContDiffOn ℝ 1 (deriv raw) (Iio 1) :=
  ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Iio).mp smooth_raw).2.2

lemma second (hx : x < 1) : HasDerivAt (deriv raw) (deriv (deriv raw) x) x :=
  ((smooth_first.contDiffAt (Iio_mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt

private lemma splice {f g : ℝ → ℝ} {u : ℝ}
    (e : f c = g c) (hf : HasDerivAt f u c) (hg : HasDerivAt g u c) :
    HasDerivAt (fun x => if x ≤ c then f x else g x) u c := by
  let h := fun x => if x ≤ c then f x else g x
  have a : HasDerivWithinAt h u (Iic c) c :=
    hf.hasDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
  have b : HasDerivWithinAt h u (Ici c) c := by
    refine hg.hasDerivWithinAt.congr (fun x hx => ?_) ((ite_eq_left le_rfl).trans e)
    rcases (show c ≤ x from hx).eq_or_lt with rfl|he
    · exact (ite_eq_left le_rfl).trans e
    exact ite_eq_right he.not_ge
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using a.union b

lemma cut_deriv (hc : c < 1) (x : ℝ) : HasDerivAt (cut c) (force c x) x := by
  let g := fun y => raw c + deriv raw c*(y-c) + deriv (deriv raw) c/2*(y-c)^2
  have dg (y) : HasDerivAt g (deriv raw c + deriv (deriv raw) c*(y-c)) y := by
    have d := (hasDerivAt_id' y).sub_const c
    convert ((d.const_mul (deriv raw c)).const_add (raw c)).add
      ((d.pow 2).const_mul (deriv (deriv raw) c/2)) using 1
    ring
  rcases lt_trichotomy x c with h|rfl|h
  · rw [force,ite_eq_left h.le]
    exact (first (h.trans hc)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun _ he => ite_eq_left (le_of_lt he))
  · rw [force,ite_eq_left le_rfl]
    exact splice (g := g) (by simp [g]) (first hc) (by simpa using dg x)
  rw [force,ite_eq_right h.not_ge]
  exact (dg x).congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun _ he => ite_eq_right (not_le.mpr he))

lemma force_deriv (hc : c < 1) (x : ℝ) :
    HasDerivAt (force c) (deriv (deriv raw) (min x c)) x := by
  let g := fun y => deriv raw c + deriv (deriv raw) c*(y-c)
  have dg (y) : HasDerivAt g (deriv (deriv raw) c) y := by
    simpa only [mul_one] using! ((((hasDerivAt_id' y).sub_const c).const_mul
      (deriv (deriv raw) c)).const_add (deriv raw c))
  rcases lt_trichotomy x c with h|rfl|h
  · rw [min_eq_left h.le]
    exact (second (h.trans hc)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun _ he => ite_eq_left (le_of_lt he))
  · rw [min_self]
    exact splice (g := g) (by simp [g]) (second hc) (dg x)
  rw [min_eq_right h.le]
  exact (dg x).congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun _ he => ite_eq_right (not_le.mpr he))

lemma smooth (hc : c < 1) : ContDiff ℝ 2 (cut c) := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun y => (cut_deriv hc y).differentiableAt,by simp,?_⟩
  rw [show deriv (cut c) = force c from funext fun y => (cut_deriv hc y).deriv,
    contDiff_one_iff_deriv]
  refine ⟨fun y => (force_deriv hc y).differentiableAt,?_⟩
  rw [show deriv (force c) = fun y => deriv (deriv raw) (min y c) from
    funext fun y => (force_deriv hc y).deriv]
  exact (smooth_first.continuousOn_deriv_of_isOpen isOpen_Iio le_rfl).comp_continuous
    (continuous_id.min continuous_const) (fun y => lt_of_le_of_lt (min_le_right y c) hc)

lemma raw_nonneg (x) : 0 ≤ raw x := div_nonneg (expNegInvGlue.nonneg _) (by positivity)

private lemma left_flat {f : ℝ → ℝ} (h : ∀ y ≤ 1/2, f y = 0)
    (d : HasDerivAt f (deriv f x) x) (hx : x ≤ 1/2) : deriv f x = 0 := by
  have z : HasDerivWithinAt f 0 (Iic x) x := (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
    (fun y hy => h y (le_trans hy hx)) (h _ hx)
  exact (d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
    (z.derivWithin (uniqueDiffWithinAt_Iic x))

lemma flat_first (hx : x ≤ 1/2) : deriv raw x = 0 :=
  left_flat (fun _ => flat) (first (by linarith)) hx

lemma flat_second (hx : x ≤ 1/2) : deriv (deriv raw) x = 0 :=
  left_flat (fun _ => flat_first) (second (by linarith)) hx

def rate (x : ℝ) := 3/(x-1/2)^2 + 8/(1-x)

lemma first_eq (h : 1/2 < x) (e : x < 1) : deriv raw x = raw x * rate x := by
  have p := (sub_pos.mpr h).ne'
  have v := (sub_pos.mpr e).ne'
  have a := ((hasDerivAt_const x (-3:ℝ)).div ((hasDerivAt_id' x).sub_const (1/2:ℝ)) p).exp
  have b := (((hasDerivAt_id' x).const_sub (1:ℝ)).pow 8)
  have g : raw =ᶠ[𝓝 x] fun y => exp (-3/(y-1/2))/(1-y)^8 :=
    (lt_mem_nhds h).mono fun _ t => formula t
  rw [g.deriv_eq,formula h,rate]
  erw [(a.div b (pow_ne_zero _ v)).deriv]
  simp only [Pi.div_apply,Pi.pow_apply]
  generalize x-1/2 = z at p ⊢
  generalize 1-x = u at v ⊢
  field_simp
  ring

lemma first_nonneg (e : x < 1) : 0 ≤ deriv raw x := by
  rcases le_or_gt x (1/2) with h|h
  · rw [flat_first h]
  rw [first_eq h e]
  exact mul_nonneg (raw_nonneg _) (add_nonneg (by positivity)
    (div_nonneg (by norm_num) (sub_pos.mpr e).le))

lemma second_eq (h : 1/2 < x) (e : x < 1) :
    deriv (deriv raw) x =
      raw x * (rate x ^ 2 + (-6/(x-1/2)^3 + 8/(1-x)^2)) := by
  have p := (sub_pos.mpr h).ne'
  have v := (sub_pos.mpr e).ne'
  have a := (hasDerivAt_const x (3:ℝ)).div (((hasDerivAt_id' x).sub_const
    (1/2:ℝ)).pow 2) (pow_ne_zero _ p)
  have b := (hasDerivAt_const x (8:ℝ)).div ((hasDerivAt_id' x).const_sub (1:ℝ)) v
  have d : HasDerivAt rate (-6/(x-1/2)^3 + 8/(1-x)^2) x := by
    convert! a.add b using 1
    simp only [Pi.pow_apply]
    generalize x-1/2 = z at p ⊢
    generalize 1-x = u at v ⊢
    field_simp
    ring
  have g : deriv raw =ᶠ[𝓝 x] fun y => raw y * rate y := by
    filter_upwards [lt_mem_nhds h,gt_mem_nhds e] with y hy hy' using first_eq hy hy'
  rw [g.deriv_eq]
  erw [((first e).mul d).deriv,first_eq h e]
  ring

lemma second_nonneg (e : x < 1) : 0 ≤ deriv (deriv raw) x := by
  rcases le_or_gt x (1/2) with h|h
  · rw [flat_second h]
  rw [second_eq h e]
  apply mul_nonneg (raw_nonneg _)
  have p := sub_pos.mpr h
  have v := sub_pos.mpr e
  have a : (6:ℝ)/(x-1/2)^3 ≤ (3/(x-1/2)^2)^2 := by
    have f : x-1/2 < 1 := by linarith
    generalize x-1/2 = z at p f ⊢
    field_simp
    linarith
  have b : 3/(x-1/2)^2 ≤ rate x := le_add_of_nonneg_right (by positivity)
  rw [neg_div]
  linarith [pow_le_pow_left₀ (by positivity) b 2,show 0 ≤ 8/(1-x)^2 by positivity]

lemma monotone (hc : c < 1) : Monotone (cut c) := by
  apply monotone_of_deriv_nonneg (fun y => (cut_deriv hc y).differentiableAt)
  intro y
  rw [(cut_deriv hc y).deriv,force]
  split
  · rename_i e; exact first_nonneg (e.trans_lt hc)
  rename_i e
  exact add_nonneg (first_nonneg hc) (mul_nonneg (second_nonneg hc)
    (sub_nonneg.mpr (le_of_not_ge e)))

lemma nonneg (hc : c < 1) (x : ℝ) : 0 ≤ cut c x := by
  rcases le_total x c with e|e
  · rw [cut,ite_eq_left e]; exact raw_nonneg _
  exact le_trans (by rw [cut,ite_eq_left le_rfl]; exact raw_nonneg _) (monotone hc e)

lemma curvature (hc : c < 1) :
    ∃ B : ℝ, ∀ x, deriv (deriv (cut c)) x ∈ Icc (0:ℝ) B := by
  have d := smooth_first.continuousOn_deriv_of_isOpen isOpen_Iio le_rfl
  obtain ⟨B,b⟩ := isCompact_Icc.bddAbove_image (d.mono (show Icc (1/2:ℝ) c ⊆ Iio 1 from
    fun _ h => lt_of_le_of_lt h.2 hc))
  refine ⟨max B 0,fun y => ?_⟩
  rw [show deriv (cut c) = force c from funext fun t => (cut_deriv hc t).deriv,
    (force_deriv hc y).deriv]
  refine ⟨second_nonneg ((min_le_right _ _).trans_lt hc),?_⟩
  rcases le_total (min y c) (1/2) with e|e
  · rw [flat_second e]; exact le_max_right _ _
  exact (b (mem_image_of_mem _ ⟨e,min_le_right _ _⟩)).trans (le_max_left _ _)

end Orient.Vib.FinVol.Radial
