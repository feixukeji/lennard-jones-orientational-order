import Order.WeightMeas
import Order.WordPartition

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code Fibre

variable {a : Params} {U : Correction} {j : ℕ} {p : Period}

lemma word_meas (R : Ready (run a U) j)
    (pr : ∀ Y, (run a U).admissible j p Y → Predictions (run a U) j p Y)
    (ok : ∀ Y, (run a U).admissible j p Y → AtlasOK (run a U) j p Y)
    (inp : (run a U).Input j) (hp : a.minL j ≤ p.L)
    (γ : ℝ) (n : ℕ) (σ : Fin n → Bits) (u : List Bool) :
    Measurable fun x => wordTerm (run a U) γ j p u (cloud σ x) := by
  have m (i : Fin n) : Measurable fun x : Fin n → Plane => x i := measurable_pi_apply i
  let P := fun x => word (run a U) γ j p (cloud σ x) = u
  have ev := chart_event R pr ok σ (f := id) m (P := P) (fun h => h.wordM γ u)
  exact admissible_weight (Fibre.sector R p σ (f := id) m) inp hp
    (cloud_many σ (f := id) m) ev fun _ h => h.1

lemma layout_meas (R : Ready (run a U) j)
    (pr : ∀ Y, (run a U).admissible j p Y → Predictions (run a U) j p Y)
    (ok : ∀ Y, (run a U).admissible j p Y → AtlasOK (run a U) j p Y)
    (inp : (run a U).Input j) (hp : a.minL j ≤ p.L)
    (γ : ℝ) (b : Record) : Measurable (recordDensity (run a U) j p γ b) := by
  let r := run a U
  unfold recordDensity
  apply Finset.measurable_fun_sum
  intro σ _
  let e : Fin (b.fixed+b.free) ≃ b.Label := finSumFinEquiv.symm
  let τ := fun i => colourAt σ (e i)
  let f := fun (z : b.Label → Plane) i => p.wrap (z (e i))
  have m (i) : Measurable fun z => f z i := (Fibre.wrap p).comp (measurable_pi_apply _)
  have reindex (z) : placeLabels p b z σ = cloud τ (f z) := by
    rw [placeLabels,← image_univ_equiv e,image_image]
    rfl
  let P := fun z => ∃ s, encode r γ j p (cloud τ (f z)) = layoutRecord b z s
  have ev : Event fun z => r.admissible j p (cloud τ (f z)) ∧ P z := by
    apply chart_event R pr ok τ (f := f) m
    intro A h
    apply Event.ex
    intro t
    exact h.recordM γ b.word (a := fun z : A => z.val ∘ Sum.inl)
      (b := fun z : A => z.val ∘ Sum.inr)
      (fun _ => (measurable_pi_apply _).comp measurable_subtype_coe)
      (fun _ => (measurable_pi_apply _).comp measurable_subtype_coe) t
  simp only [gives,reindex]
  exact admissible_weight (Fibre.sector R p τ (f := f) m) inp hp
    (cloud_many τ (f := f) m) ev fun _ h => h.1

lemma colour_meas {r : Run} {B : Book} {X : Cloud} {γ : ℝ}
    (enc : Encoding r j B) (eq : B.encode = encode r)
    (lo : 0 < γ) (hi : γ < 1) (hx : r.admissible j p X)
    (meas : ∀ b, Measurable (recordDensity r j p γ b)) :
    Measurable (colourWeight B r γ j p (B.encode γ j p X)) := by
  let b := encode r γ j p X
  have fixed : b.K = univ.image b.pin := (pins ..).symm
  obtain ⟨z,s,h⟩ := layout_exists (b := b) (c := b) rfl rfl rfl fixed
    (fun t ht => ((selections_ok hx).2.1 t ht).1)
  rw [eq]
  change Measurable (colourWeight B r γ j p b)
  rw [h]
  have m : Measurable (fun x : b.Space => Sum.elim (z ∘ Sum.inl) x) := by
    apply Measurable.of_eval
    rintro (i|i)
    · exact measurable_const
    exact measurable_pi_apply i
  convert ((meas b).comp m).ennreal_toReal using 1
  funext x
  simp only [Function.comp_apply,layout_section enc eq lo hi hx h,
    ENNReal.toReal_ofReal (colour_nonneg ..)]

end Orient.Rec
