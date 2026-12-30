import Orient.Swap.Str.Marginal
import Orient.Swap.Str.Coupling

/-! Re-splitting the intermediate law along a different strip. The
coordinate change is only required on a set of full trial probability.
Its log Jacobian cancels against the change of reference in the energy. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal
namespace Orient.Swap.Str

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ R : Measure X} {ν : Measure Y} {H : ℝ}

structure Chart (μ R : Measure X) (ν : Measure Y) where
  src : Set X
  tgt : Set Y
  f : X → Y
  g : Y → X
  jac : ℝ
  pos : 0 < jac
  ms : MeasurableSet src
  mt : MeasurableSet tgt
  mf : Measurable f
  mg : Measurable g
  ae : ∀ᵐ x ∂R, x ∈ src
  inv : ∀ x ∈ src, f x ∈ tgt ∧ g (f x) = x
  volume : (μ.restrict src).map f = ENNReal.ofReal jac • ν.restrict tgt

theorem change_chart (h : FullEntropy μ R H) (T : Chart μ R ν) :
    FullEntropy ν (R.map T.f) (H-Real.log T.jac) := by
  obtain ⟨pr,p,m,n,e,i,rfl⟩ := h
  let q := T.tgt.indicator (fun y => T.jac*p (T.g y))
  have qm : Measurable q := (measurable_const.mul (m.comp T.mg)).indicator T.mt
  have nn : ∀ y, 0 ≤ q y := indicator_nonneg fun y _ => mul_nonneg T.pos.le (n _)
  have eq : R.map T.f = Couple.weighted ν q := by
    have a : R = Couple.weighted (μ.restrict T.src) (fun x => p (T.g (T.f x))) := by
      calc
        R = R.restrict T.src := (Measure.restrict_eq_self_of_ae_mem T.ae).symm
        _ = _ := by
          refine (congrArg (fun U : Measure X => U.restrict T.src) e).trans ?_
          rw [restrict_withDensity T.ms]
          apply withDensity_congr_ae
          filter_upwards [ae_restrict_mem T.ms] with x hx
          simp [(T.inv x hx).2]
    refine (congrArg (Measure.map T.f) a).trans ?_
    erw [Couple.weighted_map _ T.mf (m.comp T.mg),T.volume]
    have eq : (fun y => ENNReal.ofReal (q y)) = ENNReal.ofReal T.jac •
        T.tgt.indicator (fun y => ENNReal.ofReal (p (T.g y))) := by
      funext y
      by_cases hy : y ∈ T.tgt
      · simp only [q,indicator_of_mem hy,Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul T.pos.le]
      simp [q,hy]
    unfold Couple.weighted
    rw [withDensity_smul_measure,eq,withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      withDensity_indicator T.mt]
    rfl
  have positive : ∀ᵐ x ∂R, 0 < p x := by
    rw [e,ae_withDensity_iff m.ennreal_ofReal]
    exact .of_forall fun x hx => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have l : (fun x => Real.log (q (T.f x))) =ᵐ[R] fun x => Real.log T.jac + Real.log (p x) := by
    filter_upwards [T.ae,positive] with x hx hp
    rw [show q (T.f x) = T.jac*p x by simp [q,(T.inv _ hx).1,(T.inv _ hx).2],
      Real.log_mul T.pos.ne' hp.ne']
  refine ⟨(Measure.isProbabilityMeasure_map_iff T.mf.aemeasurable).mpr pr,q,qm,nn,eq,
    (integrable_map_measure qm.log.aestronglyMeasurable T.mf.aemeasurable).mpr
      (((integrable_const _).add i).congr l.symm),?_⟩
  rw [integral_map T.mf.aemeasurable qm.log.aestronglyMeasurable,integral_congr_ae l,
    integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul]
  ring

lemma adjusted_energy (T : Chart μ R ν) [IsProbabilityMeasure R]
    {E : X → ℝ} {K : Y → ℝ} (i : Integrable E R) (m : Measurable K)
    (eq : ∀ᵐ x ∂R, K (T.f x) = E x-Real.log T.jac) :
    Integrable K (R.map T.f) ∧
      (∫ z, K z ∂R.map T.f) = (∫ x, E x ∂R) - Real.log T.jac := by
  refine ⟨(integrable_map_measure m.aestronglyMeasurable T.mf.aemeasurable).mpr
    ((i.sub (integrable_const _)).congr (EventuallyEq.symm eq)),?_⟩
  rw [integral_map T.mf.aemeasurable m.aestronglyMeasurable,integral_congr_ae eq,
    integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul]

variable {d e : ℕ} {P : Measure (Vec d)} {Q : Measure (Vec e)}
  {B : System d} {C : System e} {F : Fibre P B.vol}

theorem rechart (p : HasEntropy P H) (ff : F.finite) (i : Integrable B.energy F.law)
    (T : Chart (volume.prod B.vol) F.law (volume.prod C.vol))
    (eq : ∀ᵐ x ∂F.law, C.energy (T.f x) = B.energy x - Real.log T.jac)
    (m : (F.law.map T.f).map Prod.fst = Q) (lp : MemLp id 2 Q) :
    ∃ (h : ℝ) (g : Fibre Q C.vol), HasEntropy Q h ∧ g.law = F.law.map T.f ∧
      g.finite ∧ Integrable C.energy g.law ∧ value B H F = value C h g := by
  have := p.1
  obtain ⟨h,g,q,u,v,k⟩ := Fibre.split (change_chart (Fibre.join p ff) T) m lp
  obtain ⟨j,l⟩ := adjusted_energy T i C.meas eq
  rw [← u] at j l
  exact ⟨h,g,q,u,v,j,by unfold value; linarith only [k,l]⟩

variable {V : Finset Lattice} {M c Z : ℝ} {L : Laws V M}

theorem complete (p : HasEntropy P H) (ff : F.finite) (i : Integrable B.energy F.law)
    (Y : Reference L c Z) (T : Chart (volume.prod B.vol) F.law (volume : Measure (Vec Y.dim)))
    (eq : ∀ᵐ x ∂F.law, Y.K (T.f x) = B.energy x - Real.log T.jac)
    (lp : MemLp id 2 (F.law.map T.f)) (support : ∀ᵐ x ∂F.law, T.f x ∈ Y.support)
    (source : (F.law.map T.f).map Y.read = L.source) :
    ∃ O : Complete Y, value B H F = O.value := by
  have := p.1
  obtain ⟨pr,density⟩ := change_chart (Fibre.join p ff) T
  obtain ⟨j,l⟩ := adjusted_energy T i Y.km eq
  have feasible := (ae_map_iff T.mf.aemeasurable Y.sm).mpr support
  let O : Complete Y := ⟨_,_,⟨pr,lp,density⟩,feasible,j,source⟩
  refine ⟨O,?_⟩
  simp only [value,Complete.value,O,l]
  ring

end Orient.Swap.Str
