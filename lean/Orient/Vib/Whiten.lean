import Orient.Vib.Coordinates
import Orient.Vib.Entropy

/-! Flatten the two components at each free vertex. The input on a record
uses product volume, while `MidpointTransport` uses Euclidean volume. -/
noncomputable section
open LJ MeasureTheory Set Filter
open scoped ENNReal
namespace Orient.Vib

def flatten (b : Record) : b.Space ≃L[ℝ] Vec (b.free*2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun j =>
        let p : Fin b.free × Fin 2 := finProdFinEquiv.symm j
        x p.1 p.2
      invFun := fun y i => WithLp.toLp 2 fun k => y (finProdFinEquiv (i,k))
      left_inv := by intro x; ext i k; simp
      right_inv := by
        intro y
        ext j
        let e : Fin b.free × Fin 2 ≃ Fin (b.free*2) := finProdFinEquiv
        change y (e (e.symm j)) = y j
        rw [Equiv.apply_symm_apply]
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }

private def cube (n : ℕ) : Set (Vec n) :=
  {x | ∀ j, x j ∈ Icc (0:ℝ) 1}

private lemma cube_meas (n : ℕ) : MeasurableSet (cube n) := by
  simp only [cube,ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (show Measurable (fun x : Vec n => x j) by fun_prop) measurableSet_Icc

private lemma cube_volume (n : ℕ) : volume (cube n) = 1 := by
  let S : Set (Fin n → ℝ) := univ.pi fun _ => Icc 0 1
  have e : cube n = WithLp.ofLp ⁻¹' S := by
    ext x
    simp only [cube,S,mem_ofPred_eq,mem_preimage,Set.mem_pi,mem_univ,true_implies]
  have ms : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have p := PiLp.volume_preserving_ofLp (Fin n)
  rw [e,← Measure.map_apply p.measurable ms,p.map_eq,volume_pi,Measure.pi_pi]
  simp [Real.volume_Icc]

lemma flatten_volume (b : Record) : MeasurePreserving (flatten b) volume volume := by
  let f := flatten b
  have a : f ⁻¹' cube (b.free*2) = univ.pi (fun _ => cube 2) := by
    ext x
    change (∀ j, (f x) j ∈ Icc (0:ℝ) 1) ↔ _
    rw [Set.mem_pi]
    constructor
    · intro h i _ k
      have w := h (finProdFinEquiv (i,k))
      change x (finProdFinEquiv.symm (finProdFinEquiv (i,k))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i,k))).2 ∈ _ at w
      simpa only [Equiv.symm_apply_apply] using w
    · intro h j
      let q : Fin b.free × Fin 2 := finProdFinEquiv.symm j
      exact h q.1 (mem_univ _) q.2
  let μ := (volume : Measure b.Space).map f
  have : μ.IsAddHaarMeasure := f.isAddHaarMeasure_map volume
  have v : μ (cube (b.free*2)) = 1 := by
    unfold μ
    rw [Measure.map_apply f.continuous.measurable (cube_meas _),a,volume_pi,Measure.pi_pi]
    simp [show volume (cube 2) = 1 from cube_volume 2]
  have e := Measure.isAddLeftInvariant_eq_smul μ volume
  have q := congrArg (fun ν : Measure (Vec (b.free*2)) => ν (cube (b.free*2))) e
  simp only [v,Measure.smul_apply,cube_volume] at q
  let c := Measure.addHaarScalarFactor μ volume
  have w : (1:ℝ≥0∞) = c := by simpa [c,smul_eq_mul] using q
  refine ⟨f.continuous.measurable,e.trans ?_⟩
  change (c:ℝ≥0∞) • (volume : Measure (Vec (b.free*2))) = volume
  rw [← w,one_smul]

variable {b : Record} {Q : Measure b.Space} {H : ℝ}

lemma flatten_entropy [IsProbabilityMeasure Q] (h : Entropy (b := b) Q H) (m : MemLp id 2 Q) :
    HasEntropy (Q.map (flatten b)) H := by
  obtain ⟨f,hf,hn,e,i,rfl⟩ := h
  let g := flatten b
  let p := fun x => f (g.symm x)
  have hp : Measurable p := hf.comp g.symm.continuous.measurable
  have mg := g.continuous.measurable
  have w : MemLp id 2 (Q.map g) := by
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable mg.aemeasurable]
    exact g.lipschitzWith.comp_memLp (map_zero _) m
  refine ⟨(Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance,w,
    p,hp,fun x => hn _,?_,?_,?_⟩
  · have hq : (volume : Measure b.Space).map g = volume := (flatten_volume b).map_eq
    ext S hs
    rw [Measure.map_apply mg hs,e,withDensity_apply _ (mg hs),withDensity_apply _ hs]
    have d := setLIntegral_map (μ := (volume : Measure b.Space)) hs hp.ennreal_ofReal mg
    rw [hq] at d
    simpa [p] using d.symm
  · apply (integrable_map_measure hp.log.aestronglyMeasurable mg.aemeasurable).mpr
    simpa [Function.comp_def,p] using i
  rw [integral_map mg.aemeasurable hp.log.aestronglyMeasurable]
  simp [p]

def inputLaw (b : Record) (A : Frames b) (β : ℝ) (Q : Measure b.Space) :=
  (Q.map (centered b A β (∫ x, x ∂Q))).map (flatten b)

variable {r : Run} {B : Book} {j : ℕ} {p : Period} {γ : ℝ}

theorem input_entropy (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (hb : b.lift ∈ B.piece r γ j p b) (hQ : OnPiece B r γ j p b Q)
    (ent : Entropy (b := b) Q H) (A : Frames b) (hβ : 0 < r.a.β) :
    HasEntropy (inputLaw b A r.a.β Q) (H+b.free*Real.log r.a.β) ∧
      (∫ v, v ∂inputLaw b A r.a.β Q) = 0 := by
  have := hQ.1
  let y := ∫ x, x ∂Q
  have := (Measure.isProbabilityMeasure_map_iff
    (centered_meas b A r.a.β y).aemeasurable).mpr hQ.1
  refine ⟨flatten_entropy (centered_entropy ent A hβ y)
    (centered_second enc hγ hγ' hb hQ A _ _),?_⟩
  unfold inputLaw
  rw [integral_map (flatten b).continuous.measurable.aemeasurable
    (f := fun x => x) measurable_id.aestronglyMeasurable,
    (flatten b).integral_comp_comm (fun x => x),centered_mean hQ.2.1,map_zero]

theorem input_tangent (transport : MidpointTransport) (enc : Encoding r j B)
    (hγ : 0 < γ) (hγ' : γ < 1) (hb : b.lift ∈ B.piece r γ j p b)
    (hQ : OnPiece B r γ j p b Q) (ent : Entropy (b := b) Q H) (A : Frames b)
    (hβ : 0 < r.a.β) {K : Vec (b.free*2) → ℝ} (hk : SmoothEnergy K)
    {P : Measure (Vec (b.free*2))} [IsProbabilityMeasure P] {Z : ℝ} (hz : 0 < Z)
    (hp : P = volume.withDensity (fun x => ENNReal.ofReal (law K Z x))) :
    ∃ J, Coupled P (inputLaw b A r.a.β Q) J ∧
      (∀ R, Coupled P (inputLaw b A r.a.β Q) R → cost J ≤ cost R) ∧
      H+b.free*Real.log r.a.β - ((∫ x, K x ∂P)+Real.log Z) ≤ ∫ z, work K z ∂J :=
  entropy_gradient transport hk hz hp (input_entropy enc hγ hγ' hb hQ ent A hβ).1

end Orient.Vib
