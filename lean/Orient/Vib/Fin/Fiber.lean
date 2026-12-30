import Orient.Vib.Fin.Transfer

/-! Log concavity of the marginal by displacement interpolation in the
complementary coordinates. Constants depending only on the first coordinate
can be subtracted, so the same argument works with one wall removed. -/
noncomputable section
open MeasureTheory Set Orient.Couple Orient.Vib.Cpl
namespace Orient.Vib.FinVol

variable {d k : ℕ}

private lemma interp_bound (tr : MidpointTransport) (a b c : Ensemble d)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (D : ℝ)
    (h : ∀ u v, c.K ((1-t) • u + t • v) ≤ (1-t)*a.K u + t*b.K v + D) :
    (1-t)*a.value + t*b.value ≤ c.value + D := by
  obtain ⟨J,hj,_,_,path⟩ := tr d _ _ _ _ a.entropy b.entropy 0 (by simp)
  obtain ⟨H,hH,g⟩ := path t ht
  have := a.prob
  have := c.prob
  have := prob_of_coupled hj
  have u := variational c.smooth c.pos c.law_eq hH
  have i : Integrable (fun z : Sample d d => a.K z.1) J :=
    (fst_mp hj).integrable_comp_of_integrable (a.integrable a)
  have j : Integrable (fun z : Sample d d => b.K z.2) J :=
    (snd_mp hj).integrable_comp_of_integrable (b.integrable b)
  have m : Measurable (interpolate t : Sample d d → Vec d) := by unfold interpolate; fun_prop
  have v := c.smooth.1.continuous.measurable.aestronglyMeasurable
    (μ := J.map (interpolate t))
  have ic := (integrable_map_measure v m.aemeasurable).mp
    (have := hH.1; integrable_energy c.smooth hH.2.1)
  have ij : Integrable (fun z : Sample d d => (1-t)*a.K z.1 + t*b.K z.2) J :=
    (i.const_mul (1-t)).add (j.const_mul t)
  have p := integral_mono ic (ij.add (integrable_const D)) (fun z => h z.1 z.2)
  simp only [Pi.add_apply,Function.comp_apply] at p
  rw [integral_add ij (integrable_const D),integral_add (i.const_mul _) (j.const_mul _),
    integral_const_mul,integral_const_mul,first_marginal hj _ (a.integrable a),
    second_marginal hj _ (b.integrable b),integral_const,probReal_univ,one_smul] at p
  rw [integral_map m.aemeasurable v] at u
  unfold Ensemble.value at *
  linarith

def Joint (f : Vec k → Ensemble d) (ψ : Vec k → ℝ) :=
  ConvexOn ℝ univ (fun z : Vec k × Vec d => (f z.1).K z.2 - ψ z.1)

theorem Joint.convex (tr : MidpointTransport) {f : Vec k → Ensemble d} {ψ : Vec k → ℝ}
    (h : Joint f ψ) : ConvexOn ℝ univ (fun x => -(f x).value - ψ x) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ s t hs ht e
  have eq : 1-t = s := by linarith
  have p := interp_bound tr (f x) (f y) (f (s • x + t • y))
    (show t ∈ Icc (0:ℝ) 1 from ⟨ht,by linarith⟩)
    (ψ (s • x + t • y) - s*ψ x - t*ψ y) (fun u v => by
      have a := h.2 (mem_univ (x,u)) (mem_univ (y,v)) hs ht e
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a
      rw [eq]
      linarith)
  rw [eq] at p
  simp only [smul_eq_mul]
  linarith

theorem Joint.marginal (tr : MidpointTransport) {f : Vec k → Ensemble d}
    {ψ : Vec k → ℝ} (h : Joint f ψ) (A : ℝ) :
    ConvexOn ℝ univ ((fun x => A-(f x).value)-ψ) := by
  convert (h.convex tr).add_const A using 1
  funext x
  simp only [Pi.sub_apply,Pi.add_apply]; ring

end Orient.Vib.FinVol
