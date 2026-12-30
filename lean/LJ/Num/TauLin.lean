import LJ.Num.TauRow

/-! Linearity of the interpolants in the coefficient lists. -/

open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData positiveData cardinalSeries K density kernelMoment
  Pcoeff Pmoment basisMoment)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-- `a p + p'`. -/
noncomputable def lcd (a : ℝ) (p p' : CardinalData) : CardinalData :=
  ⟨a * p.C + p'.C, a * p.c₀ + p'.c₀, a * p.d₀ + p'.d₀, a • p.x + p'.x⟩

lemma density_lcd (a : ℝ) (p p' : CardinalData) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    density (lcd a p p') j t = (a : ℂ) * density p j t + density p' j t := by
  have h1 := OAI.SharpPlanar.density_positive_add (a • p.x) p'.x j ht
  rw [OAI.SharpPlanar.density_positive_smul] at h1
  simp only [density, positiveData, Complex.ofReal_zero, zero_mul, zero_add] at h1
  simp only [density, lcd]
  rw [h1]
  push_cast
  ring

lemma K_lcd (a : ℝ) (p p' : CardinalData) (ell : ℕ) (s : ℝ) :
    K (lcd a p p') ell s = a * K p ell s + K p' ell s := by
  have hp : ∀ j ∈ Finset.range 6,
      (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, density (lcd a p p') j t * kernelMoment ell s t) =
      (a : ℂ) * (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, density p j t * kernelMoment ell s t) +
      (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, density p' j t * kernelMoment ell s t) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((OAI.SharpPlanar.piece_integrable p ell j hj' s).const_mul _)
      (OAI.SharpPlanar.piece_integrable p' ell j hj' s)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [density_lcd a p p' j (OAI.SharpPlanar.piece_interval hj' ht)]
    ring
  unfold K
  rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hC : ((lcd a p p').C : ℂ) = (a : ℂ) * (p.C : ℂ) + (p'.C : ℂ) := by
    simp [lcd]
  rw [hC, ← Complex.re_ofReal_mul, ← Complex.add_re]
  congr 1
  ring

lemma cardinalSeries_lcd (a : ℝ) (p p' : CardinalData) (ell : ℕ) (s : ℝ) :
    cardinalSeries (lcd a p p') ell s = a * cardinalSeries p ell s + cardinalSeries p' ell s := by
  have e : (∑' n : Node, ((lcd a p p').x (n, false) * basisMoment false n.val ell s +
        (lcd a p p').x (n, true) * basisMoment true n.val ell s)) =
      a * (∑' n : Node, (p.x (n, false) * basisMoment false n.val ell s +
        p.x (n, true) * basisMoment true n.val ell s)) +
      ∑' n : Node, (p'.x (n, false) * basisMoment false n.val ell s +
        p'.x (n, true) * basisMoment true n.val ell s) := by
    rw [← tsum_mul_left, ← Summable.tsum_add
      ((OAI.SharpPlanar.cardinalSeries_summable p ell s).mul_left a)
      (OAI.SharpPlanar.cardinalSeries_summable p' ell s)]
    refine tsum_congr fun n => ?_
    simp only [lcd, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold cardinalSeries
  rw [e]
  simp only [lcd]
  ring

lemma HJ_lcd (a : ℝ) (p p' q q' : CardinalData) (k : ℕ) (s : ℝ) :
    HJ (lcd a p p') (lcd a q q') k s = a * HJ p q k s + HJ p' q' k s := by
  unfold HJ Hex
  rw [cardinalSeries_lcd, K_lcd]
  ring

/-- `∑ a_f w_f`. -/
noncomputable def combR (co : List (ℕ × ℝ)) (w : ℕ → ℝ) : ℝ := (co.map fun p => p.2 * w p.1).sum

/-- `∑ a_f v_f`. -/
noncomputable def combX (co : List (ℕ × ℝ)) (v : ℕ → X) : X := (co.map fun p => p.2 • v p.1).sum

/-- The combination of the lists `p f`, plus the list `y` without extra data. -/
noncomputable def combD (p : ℕ → CardinalData) (y : X) (co : List (ℕ × ℝ)) : CardinalData :=
  ⟨combR co fun f => (p f).C, combR co fun f => (p f).c₀, combR co fun f => (p f).d₀,
    combX co (fun f => (p f).x) + y⟩

lemma combD_nil (p : ℕ → CardinalData) (y : X) : combD p y [] = positiveData y := by
  simp [combD, combR, combX, positiveData]

lemma combD_cons (p : ℕ → CardinalData) (y : X) (a : ℕ × ℝ) (co : List (ℕ × ℝ)) :
    combD p y (a :: co) = lcd a.2 (p a.1) (combD p y co) := by
  simp [combD, combR, combX, lcd, add_assoc]

lemma HJ_comb (p q : ℕ → CardinalData) (y1 y2 : X) (co : List (ℕ × ℝ)) (k : ℕ) (s : ℝ) :
    HJ (combD p y1 co) (combD q y2 co) k s =
      (co.map fun a => a.2 * HJ (p a.1) (q a.1) k s).sum + HJ (positiveData y1) (positiveData y2) k s := by
  induction co with
  | nil => rw [combD_nil, combD_nil]; simp
  | cons a co ih =>
    rw [combD_cons, combD_cons, HJ_lcd, ih, List.map_cons, List.sum_cons]
    ring

lemma combJ_eq (x : ℕ → X × X) (y1 y2 : X) (co : List (ℕ × ℝ)) (k : ℕ) (s : ℝ) :
    combJ x co k s + HJ (positiveData y1) (positiveData y2) k s =
      HJ (combD (fundP x) y1 co) (combD (fundQ x) y2 co) k s := by
  rw [HJ_comb]; rfl

lemma combR_congr {co : List (ℕ × ℝ)} (hco : ∀ p ∈ co, p.1 < 30) {w w' : ℕ → ℝ}
    (h : ∀ f < 30, w f = w' f) : combR co w = combR co w' := by
  unfold combR
  congr 1
  exact List.map_congr_left fun p hp => by rw [h _ (hco p hp)]

/-! ### Lists with finitely many real coefficients -/

noncomputable def xrefR (c d : ℕ → ℝ) : X :=
  ∑ k ∈ Finset.range 138,
    (lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, false) (c (k + 1)) +
      lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, true) (d (k + 1)))

lemma xref_eq (co : Coef) : xref co =
    xrefR (fun k => (co.c.getD k 0 : ℝ) / 2 ^ 80) (fun k => (co.d.getD k 0 : ℝ) / 2 ^ 80) := rfl

lemma node_injective : Function.Injective node := fun _ _ hac =>
  nodeNat_inj (congrArg Subtype.val hac)

lemma xrefR_apply (c d : ℕ → ℝ) {k : ℕ} (hk : k < 138) (i : Bool) :
    xrefR c d (node k, i) = if i then d (k + 1) else c (k + 1) := by
  unfold xrefR
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · cases i <;> simp [lp.coeFn_add, lp.single_apply, Pi.single_apply, Prod.ext_iff]
  · intro j _ hj
    have hne : node k ≠ node j := fun h => hj (node_injective h).symm
    cases i <;> simp [lp.coeFn_add, lp.single_apply, Pi.single_apply, Prod.ext_iff, hne]
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

lemma single_lin (ni : Node × Bool) (a u v : ℝ) :
    lp.single (E := fun _ : Node × Bool => ℝ) 1 ni (a * u + v) =
      a • lp.single (E := fun _ : Node × Bool => ℝ) 1 ni u +
        lp.single (E := fun _ : Node × Bool => ℝ) 1 ni v := by
  refine lp.ext (funext fun mi => ?_)
  rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.single_apply, lp.single_apply,
    lp.single_apply]
  by_cases h : mi = ni
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma xrefR_lin (a : ℝ) (c d c' d' : ℕ → ℝ) :
    xrefR (fun k => a * c k + c' k) (fun k => a * d k + d' k) =
      a • xrefR c d + xrefR c' d' := by
  unfold xrefR
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [single_lin, single_lin, smul_add]
  abel

lemma xrefR_zero : xrefR (fun _ => 0) (fun _ => 0) = 0 := by
  have h := xrefR_lin 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  simp only [mul_zero, add_zero, zero_smul, zero_add] at h
  unfold xrefR
  refine Finset.sum_eq_zero fun k _ => ?_
  have e : ∀ ni : Node × Bool, lp.single (E := fun _ : Node × Bool => ℝ) 1 ni (0 : ℝ) = 0 := by
    intro ni
    have h1 := single_lin ni 0 0 0
    simpa using h1
  rw [e, e, add_zero]

lemma combX_xref (co : List (ℕ × ℝ)) (c d : ℕ → ℕ → ℝ) :
    combX co (fun f => xrefR (c f) (d f)) =
      xrefR (fun k => combR co fun f => c f k) (fun k => combR co fun f => d f k) := by
  induction co with
  | nil => simp [combX, combR, xrefR_zero]
  | cons a co ih =>
    have e : combX (a :: co) (fun f => xrefR (c f) (d f)) =
        a.2 • xrefR (c a.1) (d a.1) + combX co (fun f => xrefR (c f) (d f)) := by simp [combX]
    rw [e, ih, ← xrefR_lin]
    simp [combR]

lemma norm_single (ni : Node × Bool) (a : ℝ) :
    ‖lp.single (E := fun _ : Node × Bool => ℝ) 1 ni a‖ = |a| := by
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1), Real.norm_eq_abs]

lemma norm_xrefR_le (c d : ℕ → ℝ) :
    ‖xrefR c d‖ ≤ ∑ k ∈ Finset.range 138, (|c (k + 1)| + |d (k + 1)|) := by
  unfold xrefR
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_single, norm_single]

lemma combX_sub_norm_le {co : List (ℕ × ℝ)} (hco : ∀ p ∈ co, p.1 < 30) (v v' : ℕ → X)
    (w : ℕ → ℝ) (h : ∀ f < 30, ‖v f - v' f‖ ≤ w f) :
    ‖combX co v - combX co v'‖ ≤ absComb co w := by
  induction co with
  | nil => simp [combX, absComb]
  | cons a co ih =>
    have e : combX (a :: co) v - combX (a :: co) v' =
        a.2 • (v a.1 - v' a.1) + (combX co v - combX co v') := by
      simp only [combX, List.map_cons, List.sum_cons, smul_sub]
      abel
    have e2 : absComb (a :: co) w = |a.2| * w a.1 + absComb co w := by simp [absComb]
    rw [e, e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun p hp => hco p (List.mem_cons_of_mem _ hp)))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ (hco a List.mem_cons_self)) (abs_nonneg _)

end LJCheck
