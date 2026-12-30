import Order.SeamFibre
import Order.StitchGeometry

noncomputable section
open LJ LJ.Local Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

private lemma trial_mem {r : Run} {j : ℕ} {p : Period} {ν : Channel} {o t : Bool} {e : Seam}
    (h : trialSet r j p ν o t e) : e ∈ r.seams j p ν := by
  unfold trialSet at h
  split at h
  · exact h
  split at h <;> exact h.1

private lemma seam_family {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000) (hi : (run a U).Input j)
    (m : Vib.Margin a ((run a U).spacing j))
    {L : ℝ} (reg : Regular a.η L ((run a U).zeroBit j)) (o t : Bool) :
    cloudFamily (seamWeight (run a U) j p q ν o t) := by
  intro α _ C X core field
  let r := run a U
  let V := supplied (a.R j) o t
  let e := fun i => outputSeam r j p q ν o t (C i) (extendByZero V (X i))
  have mx := (extendByZero V).continuous_of_finiteDimensional.measurable.comp field
  obtain ⟨_, ok, cost, src, fill⟩ := trial_meas c ht hi m reg o t core mx
  have pass : MeasurableSet {i | trialSet r j p ν o t (e i)} := by
    cases t
    · cases o
      · exact fill
      exact src
    exact ok
  -- trialCost is the measurable extension of the negative log weight.
  have eq (i) : seamWeight r j p q ν o t (C i) (X i) =
      if trialSet r j p ν o t (e i) then
        ENNReal.ofReal (exp (-trialCost r j p q ν (e i))) else 0 := by
    change (if trialSet r j p ν o t (e i) then
      ENNReal.ofReal (exp (r.logWeight j p q ν (e i))) else 0) = _
    split
    next h => rw [trialCost, ite_eq_left (trial_mem h), neg_neg]
    rfl
  change Measurable fun i => seamWeight r j p q ν o t (C i) (X i)
  rw [funext eq]
  exact Measurable.ite pass cost.neg.exp.ennreal_ofReal measurable_const

private lemma physical_family {r : Run} {j : ℕ} {p q : Period} {ν : Channel} {o t : Bool}
    (m : cloudFamily (seamWeight r j p q ν o t)) :
    cloudFamily (physicalWeight r j p q ν o t) := by
  intro α _ C X core field
  have scaled : Measurable fun w => scaledInput r.a j (r.spacing j) p ν (X w) := by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_const (a := √r.a.β)).smul
      ((rotP (angle (r.a.R j) p ν)).symm.continuous.measurable.comp
        (((measurable_pi_apply i).comp field).sub_const (motion (r.a.R j) (r.spacing j) p ν i)))
  exact (m _ core scaled).const_mul _

-- The change of variables acts only on the supplied labels. Each label
-- contributes two real coordinates, hence one factor of β.
private lemma seam_jacobian (r : Run) (hb : 0 < r.a.β) (j : ℕ) (p q : Period)
    (ν : Channel) (o t : Bool) :
    seamMass r j p q ν o t =
      ∫⁻ Y, ∫⁻ d, physicalWeight r j p q ν o t (Evo.Dyn.draw d) Y ∂coreVol r j p ν o := by
  let V := supplied (r.a.R j) o t
  let θ := angle (r.a.R j) p ν
  let T : V → Plane := fun i => motion (r.a.R j) (r.spacing j) p ν i
  let F (X : V → Plane) := ∫⁻ d, seamWeight r j p q ν o t (Evo.Dyn.draw d) X ∂coreVol r j p ν o
  let J := ENNReal.ofReal (r.a.β^V.card)
  have pos : J ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hb _)).ne'
  have jac : (∫⁻ Y, F (Evo.displacement r.a.β θ T Y)) = J⁻¹ * ∫⁻ X, F X := by
    simpa only [Fintype.card_coe, J] using Evo.jacobian hb θ T F
  symm
  simp only [physicalWeight, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change J * (∫⁻ Y, F (Evo.displacement r.a.β θ T Y)) = ∫⁻ X, F X
  rw [jac, ← mul_assoc, ENNReal.mul_inv_cancel pos ENNReal.ofReal_ne_top, one_mul]

private lemma trial_domain (a : Params) (U : Correction) (j : ℕ) (p q : Period)
    (ν : Channel) (t : Bool) :
    let A := trialDomain (run a U) j p q ν t
    MeasurableSet A ∧ A ⊆ (if t then q else p).domain := by
  cases t
  · exact ⟨Evo.Dyn.polygon_meas a j p (measurable_const (a := ν.1)) (fun _ => ν.2.1)
      (measurable_const (a := ν.2.2)) measurable_id, fun _ h => h.1⟩
  exact ⟨q.domain_measurable, Set.Subset.rfl⟩

private lemma core_short {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : End.Context a U j p q ν) (o t : Bool) :
    ∀ x ∈ coreWindow (run a U) j p ν o,
      ‖x-centre (a.R j) p ν‖ ≤ (if t then q else p).L/8 := by
  have long : 100*End.length (run a U) j ≤ (if t then q else p).L :=
    c.long ⟨o,t,∅,∅,0,0⟩
  intro x hx
  unfold coreWindow at hx
  split at hx
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact hx.trans (by linarith only [long, c.lp])
  exact hx.elim

private lemma scaled_sites {a : Params} {j : ℕ} {l : ℝ} {p : Period} {ν : Channel}
    {o t : Bool} (hb : 0 < a.β) (b : Period) (Y : supplySpace (a.R j) o t) :
    let V := supplied (a.R j) o t
    let X := extendByZero V (scaledInput a j l p ν Y)
    wrappedSites b (physical a j l p ν X) V = zeroLabels (fun i => b.wrap (Y i)) := by
  intro V X
  have read (i : V) : physical a j l p ν X i = Y i := scaled_read hb Y i
  rw [wrapped_labels, zeroLabels]
  conv_lhs => arg 2; rw [← Finset.attach_image_val (s := V)]
  rw [Finset.image_image, Finset.attach_eq_univ]
  exact Finset.image_congr fun i _ => Prod.ext (congrArg b.wrap (read i)) rfl

private lemma physical_support {a : Params} {U : Correction} {j : ℕ} {p q : Period}
    {ν : Channel} (hb : 0 < a.β) (o t : Bool) :
    let r := run a U
    let b := if t then q else p
    let A := trialDomain r j p q ν t
    ∀ D Y, physicalWeight r j p q ν o t D Y ≠ 0 →
      (∀ d ∈ D, b.wrap d.1 ∈ A) ∧ ∀ i, b.wrap (Y i) ∈ A := by
  cases t with
  | true =>
    intro r b A D Y _
    exact ⟨fun d _ => (q.wrap_spec d.1).1, fun i => (q.wrap_spec (Y i)).1⟩
  | false =>
    intro r b A D Y nz
    let V := supplied (a.R j) o false
    let X := extendByZero V (scaledInput a j (r.spacing j) p ν Y)
    let e := outputSeam r j p q ν o false D X
    have pass : trialSet r j p ν o false e := by
      by_contra bad
      exact nz (mul_eq_zero_of_right _ (ite_eq_right bad))
    have dom : ∀ u ∈ e.physical, u.1 ∈ A := (End.prescribed (trial_mem pass) rfl).2.2.1
    change ∀ u ∈ wrappedSites p (physical a j (r.spacing j) p ν X) V ∪ End.down p D,
      u.1 ∈ A at dom
    rw [scaled_sites (l := r.spacing j) (p := p) (ν := ν) hb p Y] at dom
    constructor
    · intro d hd
      exact dom (p.wrap d.1, d.2) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩))
    intro i
    exact dom (p.wrap (Y i), ∅)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem seam_integration {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000) (hi : (run a U).Input j)
    (m : Vib.Margin a ((run a U).spacing j))
    {L : ℝ} (reg : Regular a.η L ((run a U).zeroBit j)) (o t : Bool) :
    let r := run a U
    seamMass r j p q ν o t =
      integrate (a.topBit j+1) (trialDomain r j p q ν t) (fibreMass r j p q ν o t) := by
  intro r
  let b := if t then q else p
  let z := centre (a.R j) p ν
  let A := trialDomain r j p q ν t
  let B := coreWindow r j p ν o
  let H := physicalWeight r j p q ν o t
  have mh : cloudFamily H := physical_family (seam_family c ht hi m reg o t)
  obtain ⟨ma, sub⟩ := trial_domain a U j p q ν t
  have mb : MeasurableSet B := core_window_meas r j p ν o
  have ml : cloudFamily (liftedDensity b z B H) :=
    fun _ _ _ _ d u => lifted_meas b z mb mh d u
  refine (seam_jacobian r c.cold.1 j p q ν o t).trans ?_
  exact (lift_integration (a.topBit j+1) b z ma sub mb (core_short c o t) (H := H) mh
    (physical_support (U := U) (j := j) (p := p) (q := q) (ν := ν) c.cold.1 o t)).trans
      (label_integration (a.topBit j+1) A ml)

end Orient.Swap.Str
