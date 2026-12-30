import Order.RecordCoordinates
import Order.LabelVolume

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {γ : ℝ} {B : Book} {X : Cloud}

theorem layout_mass (enc : Encoding r j B) (eq : B.encode = encode r)
    (lo : 0 < γ) (hi : γ < 1) (hl : r.spacing j ≤ 1) (hx : r.admissible j p X)
    (meas : ∀ b, Measurable (recordDensity r j p γ b)) (A : ℝ)
    (bound : ∀ Y, r.admissible j p Y →
      let c := B.encode γ j p Y
      (∫⁻ x, ENNReal.ofReal (colourWeight B r γ j p c x)) ≤
        ENNReal.ofReal (exp (A-c.word.length-16*c.fixed))) :
    let b := encode r γ j p X
    (∫⁻ z, recordDensity r j p γ b z) ≤ ENNReal.ofReal (exp (A-b.word.length)) := by
  intro b
  let D := pinRegion p (r.a.M j) b.fixed (fixed r j p X)
  let C := ENNReal.ofReal (exp (A-b.word.length-16*b.fixed))
  have section_bound (a : Fin b.fixed → Plane) :
      (∫⁻ x : b.Space, recordDensity r j p γ b (Sum.elim a x)) ≤
        D.indicator (fun _ => C) a := by
    by_cases exists_layout : ∃ (x : b.Space) (σ : Paint b (r.a.topBit j+1)),
        gives r j p γ b (Sum.elim a x) σ
    · obtain ⟨x, σ, adm, tags, record⟩ := exists_layout
      have pins : wordPins r j p X γ a := by
        obtain ⟨count, pos⟩ := layout_pin record
        exact ⟨placeLabels p b (Sum.elim a x) σ, adm, (congrArg Record.word record).symm,
          count, pos⟩
      have inside : a ∈ D := word_region hx hl pins
      rw [Set.indicator_of_mem inside]
      have pay := bound _ adm
      rw [eq, record] at pay
      refine le_trans (le_of_eq ?_) pay
      exact lintegral_congr fun u => layout_section enc eq lo hi adm record u
    have zero (x : b.Space) : recordDensity r j p γ b (Sum.elim a x) = 0 := by
      unfold recordDensity
      exact sum_eq_zero fun σ _ => ite_eq_right fun h => exists_layout ⟨x, σ, h⟩
    simp only [zero, lintegral_zero]
    exact bot_le
  rw [split_labels b _ (meas b)]
  refine (lintegral_mono section_bound).trans ?_
  have md : MeasurableSet D := pinRegion_meas _ _ _ _
  rw [lintegral_indicator_const md]
  have area := sorted_pins p (r.a.M j) b.fixed (fixed r j p X) rfl
  refine (mul_le_mul_of_nonneg_left area (show 0 ≤ C from bot_le)).trans_eq ?_
  unfold C
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, sub_add_cancel]

end Orient.Rec
