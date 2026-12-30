import Order.IdealTrialRead

noncomputable section
open LJ MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str.IdealTrial
open Concrete

variable {r : Run} {j d n : ℕ} {p q : Period} {ν : Channel} {G : Gibbs d}
  {c K J : ℝ} {A : Set (Vec d)} {I : Ideal r.a j G c} {T : Field (r.a.M j) ≃L[ℝ] Vec d}

lemma input (hm : 0 < r.a.M j) (pos : 0 < J)
    (vol : (volume : Measure (Field (r.a.M j))).map T = ENNReal.ofReal J • volume)
    (read : ∀ x, I.read x = fullRead hm (T.symm x))
    (ma : MeasurableSet A) (half : 1/2 ≤ G.P.real A)
    (meas : Measurable (seamCost r j p q ν false true))
    (sample : ∀ x ∈ A, let e := sampledSeam r j p q ν (I.read x)
      IdealSample r j p q ν K e ∧ -r.logWeight j p q ν e = G.K x + log J) :
    ∃ Y : SeamLaw r j p q ν false true,
      (∀ᵐ z ∂Y.law, freshSeam r j p q ν K (seamRead r j p q ν false true z)) ∧
      (∀ n, Y.read n = (cond G.P A).map (cut (region (r.a.R j) n) ∘ I.read)) ∧
      Y.score = G.Z + log (G.P.real A) := by
  have nz : G.P A ≠ 0 := fun z => by simp [measureReal_def,z] at half; norm_num at half
  let P := cond G.P A
  let H := (∫ x, G.K x ∂P) + G.Z + log (G.P.real A)
  have ent : FullEntropy volume P H :=
    ⟨(G.cond_entropy ma nz).1,(G.cond_entropy ma nz).2.2⟩
  have : IsProbabilityMeasure P := ent.prob
  let D := fromModel (r := r) p ν pos vol P
  have eq (x : Vec d) : seamRead r j p q ν false true (D.f x) =
      sampledSeam r j p q ν (I.read x) :=
    decode_seam r j p q ν (decode_field hm read x) (empty_draw _)
  have fresh : ∀ᵐ z ∂P.map D.f, freshSeam r j p q ν K (seamRead r j p q ν false true z) := by
    refine projected_support (D.mf.measurePreserving P) ?_
    filter_upwards [G.restricted ma] with x hx
    rw [eq]
    exact ⟨(sample x hx).1,rfl,rfl⟩
  have adj : ∀ᵐ x ∂P, seamCost r j p q ν false true (D.f x) = G.K x - log D.jac := by
    filter_upwards [G.restricted ma] with x hx
    obtain ⟨good,cost⟩ := sample x hx
    rw [seamCost,Function.comp_apply,eq,trialCost,ite_eq_left good.1,cost,
      show D.jac = J⁻¹ from rfl,log_inv,sub_neg_eq_add]
  obtain ⟨energy,avg⟩ := adjusted_energy D (G.cond_ok nz).1 meas adj
  let Y : SeamLaw r j p q ν false true :=
    ⟨P.map D.f,H-log D.jac,change_chart ent D,energy,fresh.mono fun _ h => h.1.1⟩
  refine ⟨Y,fresh,?_,?_⟩
  · intro m
    change ((P.map D.f).map (fieldRead r.a j false true)).map (cut (region (r.a.R j) m)) = _
    rw [Measure.map_map (field_read_meas ..) D.mf,
      Measure.map_map (cut_meas _) ((field_read_meas ..).comp D.mf)]
    exact congrArg (fun f => P.map f) (funext (decode_cut hm read m))
  change H - log D.jac - (∫ z, seamCost r j p q ν false true z ∂P.map D.f) = _
  rw [avg]
  unfold H
  ring

lemma reference_value (I : Ideal r.a j G c) (L : FieldLaws r.a j n)
    (ma : MeasurableSet A) (half : 1/2 ≤ G.P.real A)
    (marg : (cond G.P A).map (cut (region (r.a.R j) n) ∘ I.read) = L.ideal) :
    (I.reference L ma half marg).value = G.Z + log (G.P.real A) := by
  change (∫ x, G.K x ∂cond G.P A) + G.Z + log (G.P.real A) -
    (∫ x, G.K x ∂cond G.P A) = _
  ring

lemma output (hm : 0 < r.a.M j) (pos : 0 < J)
    (vol : (volume : Measure (Field (r.a.M j))).map T = ENNReal.ofReal J • volume)
    (read : ∀ x, I.read x = fullRead hm (T.symm x))
    (L : FieldLaws r.a j n) (ma : MeasurableSet A) (half : 1/2 ≤ G.P.real A)
    (marg : (cond G.P A).map (cut (region (r.a.R j) n) ∘ I.read) = L.ideal)
    (Z : SeamLaw r j p q ν false true) (source : Z.read n = L.source)
    (lp : MemLp id 2 (Z.law.map (encode T)))
    (valid : ∀ᵐ z ∂Z.law, encode T z ∈ G.support ∧
      G.K (encode T z) = seamCost r j p q ν false true z - log J) :
    ∃ O : Complete (I.reference L ma half marg), Z.score = O.value := by
  let E := toModel pos vol Z
  obtain ⟨prob,density⟩ := change_chart Z.ent E
  obtain ⟨energy,avg⟩ := adjusted_energy E Z.energy G.km (valid.mono fun _ h => h.2)
  have feasible : ∀ᵐ x ∂Z.law.map E.f, x ∈ G.support :=
    (ae_map_iff E.mf.aemeasurable G.sm).mpr (valid.mono fun _ h => h.1)
  have projected : (Z.law.map E.f).map (cut (region (r.a.R j) n) ∘ I.read) = L.source := by
    rw [← source,SeamLaw.read,SeamLaw.fields,Measure.map_map ((cut_meas _).comp I.meas) E.mf,
      Measure.map_map (cut_meas _) (field_read_meas ..)]
    exact congrArg (fun f => Z.law.map f) (funext (encode_cut hm read n))
  let O : Complete (I.reference L ma half marg) :=
    ⟨Z.law.map E.f,Z.entropy-log E.jac,⟨prob,lp,density⟩,feasible,energy,projected⟩
  refine ⟨O,?_⟩
  change Z.entropy - (∫ z, seamCost r j p q ν false true z ∂Z.law) =
    Z.entropy - log E.jac - (∫ x, G.K x ∂Z.law.map E.f)
  rw [avg]
  ring

end Orient.Swap.Str.IdealTrial
