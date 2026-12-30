import Order.WordChange
import Order.LayoutMass
import Order.LayoutMeas

/-! A nonzero word gives a unique particle number. This allows one
application of Kraft's inequality over all the original sectors. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {γ : ℝ} {B : Book}

private lemma word_hit {u : List Bool} (mass : (∑' n, sectorMass r γ j p u n) ≠ 0) :
    ∃ X, r.admissible j p X ∧ word r γ j p X = u := by
  by_contra none
  apply mass
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  by_contra h
  obtain ⟨X,hx,e,_⟩ := sector_hit h
  exact none ⟨X,hx,e⟩

lemma mass_at_size (he : 0 < r.a.η)
    (atlas : ∀ Y, r.admissible j p Y → AtlasOK r j p Y)
    {X : Cloud} (hx : r.admissible j p X) :
    (∑' n, sectorMass r γ j p (word r γ j p X) n) =
      sectorMass r γ j p (word r γ j p X) X.card := by
  refine tsum_eq_single X.card fun n ne => ?_
  by_contra h
  obtain ⟨Y,hy,e,card⟩ := sector_hit h
  obtain ⟨k,m⟩ := word_sizes hy hx (atlas Y hy) (atlas X hx) e
  have t := (decode_cloud (γ := γ) hy he (atlas Y hy)).1
  rw [k,m,(decode_cloud (γ := γ) hx he (atlas X hx)).1,card] at t
  exact ne t.symm

theorem word_sum (v : r.a.Valid) (sp : r.Spaced j) (ref : r.reference j p)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (atlas : ∀ Y, r.admissible j p Y → AtlasOK r j p Y)
    (term : ∀ (n : ℕ) (τ : Fin n → Bits) (u : List Bool),
      Measurable fun x => wordTerm r γ j p u (Fibre.cloud τ x))
    (meas : ∀ b, Measurable (recordDensity r j p γ b)) (A : ℝ)
    (bound : ∀ Y, r.admissible j p Y →
      let c := B.encode γ j p Y
      (∫⁻ x, ENNReal.ofReal (colourWeight B r γ j p c x)) ≤
        ENNReal.ofReal (exp (A-c.word.length-16*c.fixed))) :
    r.Zbad j p ≤ ENNReal.ofReal (exp A) := by
  have he := v.2.2.1
  have one : 1 ≤ r.tRef j := v.2.2.2.1.le.trans (sp.1 j le_rfl).1.1
  have hl : r.spacing j ≤ 1 :=
    (Exp.ell_le (hn _) r.a.w.hm one).trans (Vib.spacing_le_one (hn _) r.a.w.hm)
  refine (word_partition he ref term).trans (word_mass _ ?_ ?_)
  · intro u h v k pre
    obtain ⟨X,hx,rfl⟩ := word_hit h
    obtain ⟨Y,hy,rfl⟩ := word_hit k
    exact (word_decode hx hy pre).1
  intro u
  by_cases h : (∑' n, sectorMass r γ j p u n) = 0
  · rw [h]; exact bot_le
  obtain ⟨X,hx,rfl⟩ := word_hit h
  rw [mass_at_size he atlas hx]
  exact (word_change he atlas hx rfl meas).trans (layout_mass enc eq lo hi hl hx meas A bound)

end Orient.Rec
