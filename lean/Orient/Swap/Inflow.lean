import Orient.Swap.Jet.Fees
import Orient.Swap.Jet.Coefficient

/-! Lemma 8.1: the zeroth order inequality and the remaining positive
orders. A single polynomial exponent may depend on the window. -/
noncomputable section
open LJ Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

def WordBound (r : Run) (j d : ℕ) (p : Period) (z : Plane) (t : ℝ) (X : Cloud) (ops : Word) :=
  let B := (r.a.R j:ℝ)^d
  ∀ A ∈ X.powerset, ∀ f : r.labels j (X \ A), relative r j p z t (X \ A) A f d B B ops

def Higher (r : Run) (j d : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ z ∈ p.domain, ∀ X, r.sectorOK j p X →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ ops : Word, 0 < ops.length → ops.length ≤ 7 →
      (∀ op ∈ ops, ∃ x ∈ X, x.1 = op.1) → WordBound r j d p z t X ops

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane} {X : Cloud}
  {t : ℝ}

lemma empty_bound {r : Run} (hr : 1 ≤ (r.a.R j:ℝ)) : WordBound r j d p z t X [] := by
  intro A _ f Y
  dsimp only
  refine le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ?_
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
    (one_le_pow₀ (le_add_of_nonneg_right (le_max_left _ _)))

theorem estimates_of_higher (n : Numeric a) (v : a.Valid) (c : a.Cold) (rs : RefillScale a)
    (sc : LocalScale a) (rate : RateScale a) (s : SpokeScale a) (fees : FeeScale a d)
    (ts : TestScale a) (sp : (run a U).Spaced j) (jet : Higher (run a U) j d) :
    JetEstimates (run a U) j := by
  intro p hp z hz X hx
  let B := (a.R j:ℝ)^d
  refine ⟨d,B,B,by unfold B; positivity,?_,fees_total n v c rs sc rate s fees sp hp hz hx⟩
  intro A hA f
  have sub : X \ A ⊆ X := Finset.sdiff_subset
  exact ⟨exit_bound n v c ts sc rate sp hp (label_channel hz (sector_sub hx sub) f) A,
    fun t ht ops len mem => by
      cases ops with
      | nil => exact empty_bound (r := run a U) (X := X) (rs.one n j) A hA f
      | cons op ops =>
        exact jet p hp z hz X hx t ht _ (by simp) len mem A hA f⟩

theorem incoming_of_higher
    (h : ∀ w, ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      let r := run a U
      ∀ j, r.Input j → r.Spaced j → Gates r j → r.Four j → Higher r j d) :
    Incoming D := by
  apply incoming_of_estimates
  intro w
  obtain ⟨d,h⟩ := h w
  filter_upwards [refill_scale w,local_scale w,rate_scale w,spoke_scale w,fee_scale w d,
    test_scale w,h] with a rs sc rate s fees ts e
  intro n v c U hu j hi sp g four
  exact estimates_of_higher n v c rs sc rate s fees ts sp (e n v c U hu j hi sp g four)

theorem higher_of_raw (rs : RefillScale a) (n : Numeric a) (v : a.Valid) (c : a.Cold)
    (sc : LocalScale a) (rate : RateScale a) (fees : FeeScale a d)
    (hi : (run a U).Input j) (four : (run a U).Four j)
    (jet : Jet.BeforeDivision (run a U) j d) : Higher (run a U) j (Jet.degree d) := by
  intro p hp z hz X hx t ht ops _ len mem A ha f
  obtain ⟨cont,e⟩ := jet p hp z hz X hx A ha f
  exact Jet.coefficient rs n v c sc rate fees hi four (sector_sub hx Finset.sdiff_subset)
    (sector_sub hx (Finset.mem_powerset.mp ha)) hp hz cont
    (fun h => ⟨(e h).1,(e h).2 t ht⟩) ops len mem

theorem incoming_of_raw
    (h : ∀ w, ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      let r := run a U
      ∀ j, r.Input j → r.Spaced j → Gates r j → r.Four j → Jet.BeforeDivision r j d) :
    Incoming D := by
  apply incoming_of_higher
  intro w
  obtain ⟨d,h⟩ := h w
  refine ⟨Jet.degree d,?_⟩
  filter_upwards [refill_scale w,local_scale w,rate_scale w,fee_scale w d,h] with a rs sc rate fees e
  intro n v c U hu r j hi sp g four
  exact higher_of_raw rs n v c sc rate fees hi four (e n v c U hu j hi sp g four)

theorem incoming_zero : Uniform D fun r _ => ∀ j, r.Spaced j → r.Four j → r.Ratio j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ z ∈ p.domain, ∀ t ∈ Icc (0:ℝ) 1,
    ∀ X, r.sectorOK j p X → r.incoming j p z t X [] (r.U j) ≤ ENNReal.ofReal (r.a.δ j) := by
  intro w
  filter_upwards [refill_scale w,local_scale w,rate_scale w,spoke_scale w,fee_scale w 0,
    test_scale w] with a rs sc rate s fees ts
  intro n v c U _ j sp four ratio p hp z hz t ht X hx
  let r := run a U
  have total := fees_total n v c rs sc rate s fees sp hp hz hx
  change _ ≤ ENNReal.ofReal (a.polynomial j * Real.exp (gain a j))
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_left total _)
  unfold Run.incoming
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun A ha => ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun f => ?_
  have hc := sector_sub hx (show X \ A ⊆ X from Finset.sdiff_subset)
  have sub := Finset.mem_powerset.mp ha
  have ex := exit_bound n v c ts sc rate sp hp (label_channel hz hc f) A
  have b := single_channel v c four ratio hp hz ht hc (sector_sub hx sub) f ex
    (by positivity : 0 ≤ (a.R j:ℝ)^0)
    (empty_bound (r := r) (X := X) (d := 0) (rs.one n j) A ha f)
  dsimp only [density] at b
  rw [Finset.sdiff_union_of_subset sub] at b
  exact b

end Orient.Swap
