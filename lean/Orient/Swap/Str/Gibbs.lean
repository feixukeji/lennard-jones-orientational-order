import Orient.Swap.Str.Rechart

/-! The variational bound with a mixed counting and Lebesgue reference.
The comparison weight need only dominate the Boltzmann weight on the
trial law. Its mass is allowed to vanish a priori. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Orient.Swap.Str

variable {X : Type} [MeasurableSpace X] {P μ : Measure X}

private lemma exp_average [IsProbabilityMeasure P] {f : X → ℝ} (hi : Integrable f P) :
    ENNReal.ofReal (Real.exp (∫ z, f z ∂P)) ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (f z)) ∂P := by
  let t := ∫ z, f z ∂P
  let g (z) := Real.exp t * (f z - t + 1)
  have i : Integrable g P :=
    ((hi.sub (integrable_const t)).add (integrable_const 1)).const_mul _
  have e : (∫ z, g z ∂P) = Real.exp t := by
    unfold g
    erw [integral_const_mul,integral_add (hi.sub (integrable_const t)) (integrable_const _),
      integral_sub hi (integrable_const t)]
    simp [t]
  have ip := i.sup (integrable_const (0:ℝ))
  calc
    _ = ENNReal.ofReal (∫ z, g z ∂P) := congrArg _ e.symm
    _ ≤ ENNReal.ofReal (∫ z, max (g z) 0 ∂P) :=
      ENNReal.ofReal_le_ofReal (MeasureTheory.integral_mono i ip fun _ => le_max_left _ _)
    _ = _ := ofReal_integral_eq_lintegral_ofReal ip (.of_forall fun _ => le_max_right _ _)
    _ ≤ _ := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (max_le
      ((mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f z-t)) (Real.exp_pos t).le).trans_eq
        (by rw [← Real.exp_add,show t+(f z-t) = f z by ring])) (Real.exp_pos _).le)

lemma weighted_value {p K : X → ℝ} {W : X → ℝ≥0∞} [IsProbabilityMeasure P]
    (pm : Measurable p) (hp : P = μ.withDensity fun z => ENNReal.ofReal (p z))
    (km : Measurable K) (i : Integrable (fun z => Real.log (p z)) P)
    (j : Integrable K P) (dom : ∀ᵐ z ∂P, ENNReal.ofReal (Real.exp (-K z)) ≤ W z) :
    ENNReal.ofReal (Real.exp (-(∫ z, Real.log (p z) ∂P) - ∫ z, K z ∂P)) ≤ ∫⁻ z, W z ∂μ := by
  let f z := -Real.log (p z)-K z
  have h := exp_average (show Integrable f P from i.neg.sub j)
  unfold f at h
  erw [integral_sub i.neg j,integral_neg] at h
  refine h.trans ?_
  rw [hp,ae_withDensity_iff pm.ennreal_ofReal] at dom
  rw [hp,lintegral_withDensity_eq_lintegral_mul _ pm.ennreal_ofReal
    (show Measurable (fun z => ENNReal.ofReal (Real.exp (-Real.log (p z)-K z))) by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [dom] with z d
  rw [Pi.mul_apply]
  by_cases a : 0 < p z
  · rw [← ENNReal.ofReal_mul a.le]
    refine le_trans (le_of_eq ?_) (d (ENNReal.ofReal_pos.mpr a).ne')
    congr 1
    conv_lhs => lhs; rw [← Real.exp_log a]
    rw [← Real.exp_add,show Real.log (p z)+(-Real.log (p z)-K z) = -K z by ring]
  simp [ENNReal.ofReal_of_nonpos (not_lt.mp a)]

variable {d : ℕ} {Q : Measure (Vec d)} {h : ℝ} {B : System d} {f : Fibre Q B.vol}
  {Z : ℝ≥0∞}

def Counts (B : System d) (f : Fibre Q B.vol) (Z : ℝ≥0∞) :=
  ∃ W : Vec d × B.space → ℝ≥0∞,
    (∀ᵐ z ∂f.law, ENNReal.ofReal (Real.exp (-B.energy z)) ≤ W z) ∧
    (∫⁻ z, W z ∂volume.prod B.vol) ≤ Z

theorem counted (e : HasEntropy Q h) (i : f.finite) (j : Integrable B.energy f.law)
    (c : Counts B f Z) : ENNReal.ofReal (Real.exp (value B h f)) ≤ Z := by
  obtain ⟨pr,q,qm,_,eq,iq,t⟩ := Fibre.join e i
  obtain ⟨W,hW,mass⟩ := c
  rw [value,t]
  exact (weighted_value qm eq B.meas iq j hW).trans mass

lemma counted_log (e : HasEntropy Q h) (i : f.finite) (j : Integrable B.energy f.law)
    (c : Counts B f Z) (fin : Z ≠ ⊤) : 0 < Z ∧ value B h f ≤ logZ Z :=
  let h := counted e i j c
  ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le h,log_lower fin h⟩

end Orient.Swap.Str
