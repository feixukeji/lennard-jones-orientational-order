import Order.LawEntropy
import Order.LayoutMeas
import Orient.Rec.Bulk

/-! Conditioning on a measurable test in a record. We truncate the
true density and the smooth energy together before normalizing. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code Evo.Dyn

variable {r : Run} {B : Book} {j : ℕ} {p : Period} {γ : ℝ} {b : Record}

lemma many_placed (p : Period) (b : Record) : Many (b.placed p) := by
  have e : b.placed p = fun x => univ.image (b.particle p x) := funext (Record.placed_eq p)
  rw [e]
  apply Many.image (x := fun i x => b.particle p x i)
  intro i
  refine Measurable.prodMk ((Fibre.wrap p).comp ?_) measurable_const
  cases i with
  | inl i => exact measurable_const
  | inr i => exact measurable_pi_apply i

theorem fibre_entropy (enc : Encoding r j B) (he : 0 < r.a.η) (lo : 0 < γ) (hi : γ < 1)
    (inp : r.Input j) (hp : r.a.minL j ≤ p.L)
    (mf : Measurable (colourWeight B r γ j p b)) {S : Set b.Space}
    (ms : MeasurableSet S) (A : ℝ)
    (bound : ∀ Q H, OnPiece B r γ j p b Q → Entropy (b := b) Q H →
      (∀ᵐ x ∂Q, x ∈ S) →
      Integrable (fun x => log (colourWeight B r γ j p b x)) Q →
      Integrable (fun x => r.smooth j p (b.placed p x)) Q →
      H + (∫ x, log (colourWeight B r γ j p b x) ∂Q) ≤ A) :
    (∫⁻ x in S, ENNReal.ofReal (colourWeight B r γ j p b x)) ≤ ENNReal.ofReal (exp A) := by
  let f := colourWeight B r γ j p b
  have V := smooth_meas he inp hp (many_placed p b)
  have e (x) : ENNReal.ofReal (S.indicator f x) = S.indicator (fun y => ENNReal.ofReal (f y)) x := by
    by_cases h : x ∈ S <;> simp [h]
  rw [← lintegral_indicator ms]
  simp_rw [← show ∀ x, ENNReal.ofReal (S.indicator f x) =
    S.indicator (fun y => ENNReal.ofReal (colourWeight B r γ j p b y)) x from e]
  refine entropy_cut (b := b) (mf.indicator ms) V
    (fun x => Set.indicator_nonneg (fun _ _ => colour_nonneg ..) x) A ?_
  intro Q H prob ix pos ent il iv
  have supp : ∀ᵐ x ∂Q, x ∈ S ∧ x ∈ B.piece r γ j p b := by
    filter_upwards [pos] with x hx
    have h : x ∈ S := by
      by_contra h
      rw [Set.indicator_of_notMem h] at hx
      exact lt_irrefl _ hx
    rw [Set.indicator_of_mem h] at hx
    exact ⟨h,(colour_ne enc lo hi he).mp hx⟩
  have el : (fun x => log (S.indicator f x)) =ᵐ[Q] (fun x => log (f x)) :=
    supp.mono fun x hx => congrArg log (Set.indicator_of_mem hx.1 f)
  have ev : (fun x => centralSmooth r j p (b.placed p x)) =ᵐ[Q]
      fun x => r.smooth j p (b.placed p x) := by
    filter_upwards [supp] with x hx
    refine ite_eq_left ⟨(colour_geometry enc lo hi he hx.2).2.1,?_⟩
    rintro q e
    cases e
    exact placed_domain
  rw [integral_congr_ae el]
  exact bound Q H ⟨prob,ix,supp.mono fun _ h => h.2⟩ ent
    (supp.mono fun _ h => h.1) (il.congr el) (iv.congr ev)

end Orient.Rec
