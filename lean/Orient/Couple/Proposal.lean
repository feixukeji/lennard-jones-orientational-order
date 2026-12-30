import Orient.Couple.Step
import Orient.Couple.Plans

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Orient.Couple
variable {d e : ℕ} {K : Vec d → ℝ} {L : Vec e → ℝ}
  {P : Measure (Vec d)} {Q : Measure (Vec e)} {J : Measure (Vec d × Vec e)}

def update (K : Vec d → ℝ) (L : Vec e → ℝ) (J : Measure (Vec d × Vec e))
    (v : Vec d) (w : Vec e) :=
  (2 : ℝ≥0∞)⁻¹ • (proposal K L J v w + proposal K L J (-v) (-w))

lemma update_coupled (hk : Continuous K) (hl : Continuous L)
    (hp : Boltzmann K P) (hq : Boltzmann L Q) (hj : Coupled P Q J)
    (v : Vec d) (w : Vec e) : Coupled P Q (update K L J v w) := by
  have h₁ := proposal_coupled hk hl hj v w
  have h₂ := proposal_coupled hk hl hj (-v) (-w)
  have hh : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    simpa [div_eq_mul_inv] using ENNReal.add_halves 1
  unfold Coupled update
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_add _ _ measurable_fst,
    Measure.map_add _ _ measurable_snd, h₁.1, h₁.2, h₂.1, h₂.2, move_add hk hp, move_add hl hq,
    smul_add, smul_add, ← add_smul, ← add_smul, hh, one_smul, one_smul]
  exact ⟨rfl,rfl⟩

def proposeAvg (K : Vec d → ℝ) (L : Vec e → ℝ) (v : Vec d) (w : Vec e)
    (f : Vec d × Vec e → ℝ) :=
  avg (fun z => accept K v z.1) (fun z => (z.1+v,z.2))
    (avg (fun z => accept L w z.2) (fun z => (z.1,z.2+w)) f)

lemma proposal_integral (hk : Continuous K) (hl : Continuous L)
    {v : Vec d} {w : Vec e} {f : Vec d × Vec e → ℝ} (hf : Measurable f)
    (hi : Integrable f (proposal K L J v w)) :
    Integrable (proposeAvg K L v w f) J ∧
    (∫ z, f z ∂proposal K L J v w) = ∫ z, proposeAvg K L v w f z ∂J := by
  have ha : Measurable (fun z : Vec d × Vec e => accept K v z.1) :=
    (cont_accept hk v).measurable.comp measurable_fst
  have hb : Measurable (fun z : Vec d × Vec e => accept L w z.2) :=
    (cont_accept hl w).measurable.comp measurable_snd
  obtain ⟨hi', he⟩ := branch_integral hb (fun z => accept_mem _ _ z.2)
    (T := fun z => (z.1,z.2+w)) (by fun_prop) hf hi
  obtain ⟨hi'', he'⟩ := branch_integral ha (fun z => accept_mem _ _ z.1)
    (T := fun z => (z.1+v,z.2)) (by fun_prop)
    (f := avg (fun z => accept L w z.2) (fun z => (z.1,z.2+w)) f)
    (by unfold avg; have := cont_accept hl w; fun_prop) hi'
  exact ⟨hi'',he.trans he'⟩

lemma update_integral (hk : Continuous K) (hl : Continuous L)
    (hp : Boltzmann K P) (hq : Boltzmann L Q) (hj : Coupled P Q J)
    (v : Vec d) (w : Vec e) {f : Vec d × Vec e → ℝ} (hf : Controlled P Q f) :
    Integrable (proposeAvg K L v w f) J ∧ Integrable (proposeAvg K L (-v) (-w) f) J ∧
      (∫ z, f z ∂update K L J v w) =
        ((∫ z, proposeAvg K L v w f z ∂J) + (∫ z, proposeAvg K L (-v) (-w) f z ∂J))/2 := by
  have hi := hf.integrable (update_coupled hk hl hp hq hj v w)
  rw [update, integrable_smul_measure (by norm_num) (by norm_num), integrable_add_measure] at hi
  have h₁ := proposal_integral hk hl hf.1.measurable hi.1
  have h₂ := proposal_integral hk hl hf.1.measurable hi.2
  refine ⟨h₁.1,h₂.1,?_⟩
  rw [update, integral_smul_measure, integral_add_measure hi.1 hi.2, h₁.2, h₂.2,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, div_eq_inv_mul]

end Orient.Couple
