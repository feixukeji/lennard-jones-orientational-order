import Order.StripMarginals
import Order.StripCost
import Order.StripChain
import Order.StripProjection

/-! Exchange of the remaining coordinates, with the strip transport in
whitened coordinates. The auxiliary reference laws are normalized to
probabilities. A measure-preserving map allows a permutation of whole
lists, including discrete counts. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace Orient.Swap

variable {X A B C D : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  {ρ : Measure A} {σ : Measure B} {τ : Measure C} {υ : Measure D}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] [IsProbabilityMeasure υ]
  {J : Measure (X × X)} {L : Measure ((X × X) × A × B)}
  {T : A × B → C × D} {F G : X × X → X}

private lemma exchange_kl [IsProbabilityMeasure J] [IsProbabilityMeasure L]
    (h : L.map Prod.fst = J) (ht : MeasurePreserving T (ρ.prod σ) (τ.prod υ))
    (hf : Measurable F) (hg : Measurable G) :
    klDiv (L.map (stripOutput F (Prod.fst ∘ T))) ((J.map F).prod τ) +
      klDiv (L.map (stripOutput G (Prod.snd ∘ T))) ((J.map G).prod υ) ≤
        klDiv L (J.prod (ρ.prod σ)) := by
  let m := Prod.map (id : X × X → X × X) T
  have hm : Measurable m := measurable_id.prodMap ht.measurable
  have he : (L.map m).map Prod.fst = J := by
    rw [Measure.map_map measurable_fst hm]; exact h
  have a := project_cost he τ υ hf hg
  have m₁ : Measurable (stripOutput (A := C) (B := D) F Prod.fst) :=
    (hf.comp measurable_fst).prodMk measurable_snd.fst
  have m₂ : Measurable (stripOutput (A := C) (B := D) G Prod.snd) :=
    (hg.comp measurable_fst).prodMk measurable_snd.snd
  rw [Measure.map_map m₁ hm,Measure.map_map m₂ hm] at a
  have e : (J.prod (ρ.prod σ)).map m = J.prod (τ.prod υ) := by
    rw [← Measure.map_prod_map _ _ measurable_id ht.measurable,Measure.map_id,ht.map_eq]
  have b := klDiv_map_le L (J.prod (ρ.prod σ)) hm
  rw [e] at b
  exact a.trans b

omit [StandardBorelSpace D] [Nonempty D] in
private lemma output_strip (h : L.map Prod.fst = J) {f : A × B → C}
    (m : Measurable f) (hf : Measurable F) :
    (L.map (stripOutput F f)).map Prod.fst = J.map F := by
  rw [Measure.map_map measurable_fst
    (show Measurable (stripOutput F f) from (hf.comp measurable_fst).prodMk (m.comp measurable_snd)),
    ← h,Measure.map_map hf measurable_fst]
  rfl

variable {d : ℕ} {P Q : Measure (Vec d)} {a b : ℝ}

/-- Lemma 7.2, entropy inequality. Sample the remaining variables independently
given the two strips, then apply the prescribed pure exchange `T`. The
finite conditional divergences specify the entropy of the input densities. -/
theorem swap_entropy (hp : HasEntropy P a) (hq : HasEntropy Q b)
    {M : Vec d →L[ℝ] Vec d} (hm : ‖M‖ < 1)
    {f : Vec d × A → ℝ≥0∞} {g : Vec d × B → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (nf : ∀ᵐ x ∂P, ∫⁻ u, f (x,u) ∂ρ = 1) (ng : ∀ᵐ x ∂Q, ∫⁻ u, g (x,u) ∂σ = 1)
    (kf : klDiv (attachLaw P ρ f) (P.prod ρ) ≠ ∞)
    (kg : klDiv (attachLaw Q σ g) (Q.prod σ) ≠ ∞)
    (ht : MeasurePreserving T (ρ.prod σ) (τ.prod υ)) :
    ∃ J, Coupled P Q J ∧ (∀ J', Coupled P Q J' → cost J ≤ cost J') ∧
      let L := attachPair J ρ σ f g
      IsProbabilityMeasure L ∧
      L.map (stripOutput Prod.fst Prod.fst) = attachLaw P ρ f ∧
      L.map (stripOutput Prod.snd Prod.snd) = attachLaw Q σ g ∧
      ∃ h k h' k' : ℝ, jointEntropy ρ (attachLaw P ρ f) h ∧
        jointEntropy σ (attachLaw Q σ g) k ∧
        jointEntropy τ (L.map (stripOutput (mix M) (Prod.fst ∘ T))) h' ∧
        jointEntropy υ (L.map (stripOutput (mix (-M)) (Prod.snd ∘ T))) k' ∧ h+k ≤ h'+k' := by
  let _ := hp.1
  let _ := hq.1
  obtain ⟨J,c,opt,⟨a',b',p',q',e⟩,_⟩ := midpointTransport d P Q a b hp hq M hm
  have := Couple.prob_of_coupled c
  let L := attachPair J ρ σ f g
  obtain ⟨j,l,r⟩ := attach_marginals (J := J) (ρ := ρ) (σ := σ) hf hg
    (by rw [c.1]; exact nf) (by rw [c.2]; exact ng)
  have il : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (by rw [j]; infer_instance)
  have v := attach_cost hf hg l r (by rw [c.1]; exact kf) (by rw [c.2]; exact kg)
  rw [c.1,c.2] at v
  rw [c.1] at l
  rw [c.2] at r
  refine ⟨J,c,opt,il,l,r,?_⟩
  have lc : IsProbabilityMeasure (attachLaw P ρ f) := by rw [← l]; infer_instance
  have rc : IsProbabilityMeasure (attachLaw Q σ g) := by rw [← r]; infer_instance
  have ma : Measurable (mix M) := by unfold mix; fun_prop
  have mb : Measurable (mix (-M)) := by unfold mix; fun_prop
  have le := (exchange_kl j ht ma mb).trans_eq v
  have top := ENNReal.add_ne_top.mpr ⟨kf,kg⟩
  obtain ⟨k₁,k₂⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top top le)
  have left : (attachLaw P ρ f).map Prod.fst = P := by
    rw [← l,output_strip j measurable_fst measurable_fst,c.1]
  have right : (attachLaw Q σ g).map Prod.fst = Q := by
    rw [← r,output_strip j measurable_snd measurable_snd,c.2]
  refine ⟨_,_,_,_,joint_entropy_chain hp left kf,joint_entropy_chain hq right kg,
    joint_entropy_chain p' (output_strip j (measurable_fst.comp ht.measurable) ma) k₁,
    joint_entropy_chain q' (output_strip j (measurable_snd.comp ht.measurable) mb) k₂,?_⟩
  have bound := ENNReal.toReal_mono top le
  rw [ENNReal.toReal_add k₁ k₂,ENNReal.toReal_add kf kg] at bound
  linarith

end Orient.Swap
