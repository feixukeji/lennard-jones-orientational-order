import Order.TrialMeasCloud
import Orient.Swap.Loc.DiscData
import Orient.Swap.Loc.Unique

/-! The two witness events are countable unions over the listed completions.
The cutoff and star products are measurable for each proposed completion. -/
noncomputable section
open LJ LJ.Local MeasureTheory
open scoped Classical
namespace Orient.Swap.Str.Trial
open Concrete Evo.Dyn

variable {α : Type} [MeasurableSpace α] {A : α → Cloud} {X F : α → Patch}

private lemma products (a : Params) (j : ℕ) (p : Period) (ν : Channel)
    (V : Finset Lattice) (l lo hi : ℝ) (d : Many A) (m : Measurable F) :
    Measurable fun i =>
      (∏ v ∈ V.filter (· ∈ band a j), cap (K₀ a*a.R j) ‖F i v-ν.1‖) *
      (∏ v ∈ V, Concrete.star (support p (ν.2.1 ∪ A i)) l lo hi 1.3 (F i v)
        (fun k => F i (v+eu k))) := by
  have s := lift_listed ((Many.const ν.2.1).union d) p
  have f (v) := (measurable_pi_apply v).comp m
  exact (Finset.measurable_fun_prod _ fun v _ => (cap_meas _).comp ((f v).sub_const ν.1).norm).mul
    (Finset.measurable_fun_prod _ fun v _ =>
      star_meas s (f v) (Measurable.of_eval fun k => f (v+eu k)) _ _ _ _)

private lemma centre_meas (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel)
    (d : Many A) (m : Measurable F) :
    Measurable fun i => centreTerm a l j p ν.2.1 (A i) ν.2.2 ν.1 ν.1 (F i) := by
  have reg := regularity_meas a j m (measurable_const (a := motion (a.R j) (l j) p ν))
  have det := detect_meas a j (l j) p (measurable_const (a := ν.1)) (fun _ => ν.2.1)
    (measurable_const (a := ν.2.2)) ((Many.const ν.2.1).union d)
  exact (products a j p ν (patch (a.R j) true) (l j) (a.τ/2) a.τ d m).mul (reg.mul det)

private lemma field_meas (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel)
    (m : Measurable F) : Measurable fun i => field a j l p ν (F i) := by
  have d := m.sub (measurable_const (a := motion (a.R j) l p ν))
  apply Measurable.of_eval
  intro v
  unfold field
  by_cases hv : v ∈ supplied (a.R j) true false
  · simp only [ite_eq_left hv]
    exact (measurable_const (a := Real.sqrt a.β)).smul
      ((rotP (angle (a.R j) p ν)).symm.continuous.measurable.comp
        ((measurable_pi_apply v).comp d))
  simp only [ite_eq_right hv]
  exact measurable_const

lemma source_meas (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel)
    (d : Many A) (m : Measurable X) :
    MeasurableSet {i | ∃ F, Source a j l p ν (A i) F ∧ X i = field a j (l j) p ν F} := by
  have s : Listed fun i => completions a j p ν (A i) true :=
    completion_listed a j p true (measurable_const (a := ν.1)) (Many.const ν.2.1)
      (measurable_const (a := ν.2.2)) d
  have eq : {i | ∃ F, Source a j l p ν (A i) F ∧ X i = field a j (l j) p ν F} =
      {i | ∃ F ∈ completions a j p ν (A i) true,
        (FillSize a j (l j) ∧ 48*K₀ a*a.R j ≤ p.L ∧ 0 < a.η) ∧
        centreTerm a l j p ν.2.1 (A i) ν.2.2 ν.1 ν.1 F ≠ 0 ∧ X i = field a j (l j) p ν F} := by
    ext i
    constructor
    · rintro ⟨F,h,e⟩
      exact ⟨F,h.good,⟨h.size,h.long,h.η⟩,h.on',e⟩
    rintro ⟨F,g,⟨size,long,η⟩,on',e⟩
    exact ⟨F,⟨size,long,η,g,on'⟩,e⟩
  rw [eq]
  exact s.some fun _ f => (fixed_pred _).inter
    ((measurableSet_eq_fun (centre_meas a j l p ν d f) measurable_const).compl.inter
      (measurableSet_eq_fun m (field_meas a j (l j) p ν f)))

lemma refill_witness_meas (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel)
    (d : Many A) (m : Measurable X) :
    MeasurableSet {i | ∃ F ∈ completions a j p ν (A i) false,
      refillTerm a l j p ν (A i) F = 1 ∧
      ∀ v, rad v < 5*a.R j → F v = physical a j (l j) p ν (X i) v} := by
  have s : Listed fun i => completions a j p ν (A i) false :=
    completion_listed a j p false (measurable_const (a := ν.1)) (Many.const ν.2.1)
      (measurable_const (a := ν.2.2)) d
  have y := physical_meas a j (l j) p ν m
  apply s.some
  intro F f
  have term : Measurable fun i => refillTerm a l j p ν (A i) (F i) :=
    (products a j p ν (patch (a.R j) false) (l j) (a.τ/10) (a.τ/8) d f).mul_const 1
  exact (measurableSet_eq_fun term measurable_const).inter (all_meas fun v =>
    (fixed_pred _).imp (measurableSet_eq_fun ((measurable_pi_apply v).comp f)
      ((measurable_pi_apply v).comp y)))

end Orient.Swap.Str.Trial
