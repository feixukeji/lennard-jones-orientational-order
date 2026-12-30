import Order.FlowFactorRegular
import Order.FlowFactorMixed

/-! A zero coefficient retains its zero bound after multiplication by
both energy factors. No regularity of a colliding target is required. -/
noncomputable section
open LJ Set Filter Topology Real
open scoped Classical
namespace Orient.Evo.Flow.Factor
open Concrete Swap.Jet Thin SectorSpace ActionEnergy

variable {r : Run} {j k : ℕ} {p : Period} {z : Plane} {t K M : ℝ} {C D A : Cloud}
  {x : Args k} {σ : Fin k → Bits} {I F : Finset (Fin k)} {i : Index}
  {q : Sample (r.a.topBit j+1)}

private lemma zero_target (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hc : Central r j p) (ok : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D)
    (f : r.labels j C) (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (col : ∀ x ∈ A, ∀ i ∈ x.2, i < r.a.topBit j+1)
    (off : r.coeff j p z t C D f.val A id = 0)
    {w : Cloud → ℝ} (hw : sectorWords r j p w M) :
    Action.RegularAt (C ∪ D) 7
      (fun v => r.coeff j p z t C D f.val A v * w (Run.move p v C ∪ A)) 0 := by
  let g := r.coeff j p z t C D f.val A
  have base : Action.RegularAt (C ∪ D) 7 g 0 :=
    ⟨((h C D ok dis z hz f A t ht).2.2.1 off t ht).down,
      (coeff_regular h η ok dis f hz ht A).2⟩
  have compat : Action.Compatible (C ∪ D) 7 g (fun v => w (Run.move p v C ∪ A)) M := by
    refine ⟨?_,.inl base.1.here⟩
    filter_upwards [h.nearby ok dis hz f A ht ht false η,sector_near ok η] with v near hv
    by_cases e : g v = 0
    · exact .inl (Action.here_down (near.2 e))
    obtain ⟨good,apart⟩ := Action.active_target hc hv.1 hv.2 dis f col e
    exact .inr (Action.target_here η hw (hv.1.sub Finset.subset_union_left) good apart _).1
  simpa only [zero_mul,mul_zero] using
    Action.clipped_product base compat ((abs_nonneg _).trans (hw.1 ∅))

lemma zero_motion (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hc : Central r j p) (ok : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D)
    (f : r.labels j C) (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (b : Estimates r j p (ActionMeasure.energy r p (r.flow j t)) M)
    (off : r.coeff j p z t C D f.val (cloud q) id = 0) :
    Action.RegularAt (C ∪ D) 7 (Action.motion r j p (Flow.integrand r j p t) C D f.val (z,q)) 0 := by
  obtain ⟨_,_,words⟩ := sector_partials (p := p) (j := j) η
  have a := zero_target h η hc ok dis f hz ht (ActionMeasure.sample_colours q) off
    ((words _ _).2 (b.exp.mask le_rfl))
  have c := Action.source_product η ((words _ _).2 (b.neg.exp.mask le_rfl)) ok a rfl
  rw [zero_mul,mul_zero] at c
  refine c.congr (EventuallyEq.trans ?_ (motion_eq h η ok dis f ht hz q).symm)
  filter_upwards [sector_near ok η] with v hv
  let Y := Run.move p v C ∪ cloud q
  let H := ActionMeasure.energy r p (r.flow j t)
  let g := r.coeff j p z t C D f.val (cloud q)
  change g v * Dyn.masked r j p (fun X => exp (H X)) Y *
    Dyn.masked r j p (fun X => exp (-H X)) (Run.move p v (C ∪ D)) =
    g v * exp (H Y - H (Run.move p v (C ∪ D)))
  by_cases e : g v = 0
  · rw [e,zero_mul,zero_mul,zero_mul]
  have good := (Action.active_target hc hv.1 hv.2 dis f (ActionMeasure.sample_colours q) e).1
  rw [Dyn.masked,Dyn.masked,ite_eq_left good,ite_eq_left hv.2,sub_eq_add_neg,exp_add,mul_assoc]

lemma zero_data (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hc : Central r j p) (hx : x ∈ domain r p k) (col : coloured r j σ)
    (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (b : Estimates r j p (ActionMeasure.energy r p (r.flow j t)) M)
    (off : coeffAt r j p t x σ i z (cloud q) I x = 0) :
    SectorPartials.Data 0 x 7 (fun y => term r j p t x σ i (z,q) y I) := by
  by_cases fit : fits r j (sites p σ x I) i
  case neg =>
    simp only [term,entry,ite_eq_right fit]
    refine SectorPartials.of_bound contDiffAt_const fun n _ => ?_
    cases n <;> simp
  let Y := sites p σ x I
  let f : r.labels j (Y \ i.1) := ⟨_,fit.2⟩
  have ok : r.sectorOK j p (Y \ i.1 ∪ i.1) := by
    rw [Finset.sdiff_union_of_subset fit.1]
    exact sites_ok hx col I
  simp only [coeffAt,ite_eq_left fit,record_self] at off
  have reg := zero_motion h η hc ok Finset.sdiff_disjoint f hz ht b (q := q) off
  simp only [term,entry,ite_eq_left fit]
  exact pull_chart η hx ok (Action.Average.motion_reads f (z,q)) reg

lemma inactive {L : ℝ} (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hc : Central r j p) (hx : x ∈ domain r p k) (col : coloured r j σ)
    (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (b : Estimates r j p (ActionMeasure.energy r p (r.flow j t)) M)
    (nn : 0 ≤ L) (terms : Action.Average.Terms r j p (Flow.integrand r j p t) L)
    (off : ∀ B, coeffAt r j p t x σ i z (cloud q) (vertex I F B) x = 0) :
    ∀ l : List (Op k), l.length ≤ 7 → ∀ B, mixed l (cutTerm r j p t x σ i (z,q) I F) x B = 0 := by
  have sm : SmoothOn 7 (domain r p k) (cutTerm r j p t x σ i (z,q) I F) :=
    fun B => (SectorPartials.to_bound (domain_open r p k) nn
      (fun _ hy => (term_data η hx col nn terms i hy (vertex I F B)).2 (z,q))).1
  exact mixed_zero (domain_open r p k) hx sm fun B =>
    zero_data h η hc hx col hz ht b (q := q) (off B)

end Orient.Evo.Flow.Factor
