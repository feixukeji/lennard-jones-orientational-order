import Orient.Evo.Rate
import Orient.Evo.Dyn.Events
import Orient.Evo.Extension
import Orient.Evo.Low.Labelled

/-! Jump counts as integrals of the incoming rate against the current
density. Time is integrated over one stage, without any stationarity assumption. -/
noncomputable section
open MeasureTheory LJ LJ.Local Set Filter
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

def current (r : Run) (i : ℕ) (p : Period) (t : ℝ) (X : Cloud) :=
  if r.sectorOK i p X then
    ENNReal.ofReal (r.W i p X * Real.exp (-t*r.exitRate i p X + r.flow i t p X - r.U i p X))
  else 0

def flux (r : Run) (i : ℕ) (p : Period) :=
  ∫⁻ t in Icc (0:ℝ) 1, (r.Z i p)⁻¹ *
    integrate (r.a.topBit i+1) p.domain (fun X =>
      ENNReal.ofReal (rate r i p X t (r.flow i t)) * current r i p t X)

def jumpBound (r : Run) (i : ℕ) (p : Period) :=
  r.a.C*r.a.δ i*p.area/(r.a.R i:ℝ)^2

variable {r : Run} {i j : ℕ} {p : Period}

lemma jumpBound_nonneg (c : r.a.Cold) : 0 ≤ jumpBound r i p := by
  have := c.1
  have := c.2.1
  have := p.area_pos
  unfold jumpBound Params.δ Params.polynomial
  positivity

def Normalized (r : Run) (i : ℕ) (p : Period) :=
  ∀ t ∈ Icc (0:ℝ) 1, integrate (r.a.topBit i+1) p.domain (current r i p t) = r.Z i p

lemma flux_bound (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK i p X →
    rate r i p X t (r.flow i t) ≤ jumpBound r i p) (norm : Normalized r i p) :
    flux r i p ≤ ENNReal.ofReal (jumpBound r i p) := by
  let B := ENNReal.ofReal (jumpBound r i p)
  have one : (∫⁻ _ in Icc (0:ℝ) 1, B) = B := by simp [Real.volume_Icc]
  refine le_trans (setLIntegral_mono' measurableSet_Icc ?_) one.le
  intro t ht
  have point (X : Cloud) : ENNReal.ofReal (rate r i p X t (r.flow i t)) * current r i p t X ≤
      B * current r i p t X := by
    by_cases hx : r.sectorOK i p X
    · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h t ht X hx)) (by positivity)
    simp [current,hx]
  refine (mul_le_mul_of_nonneg_left (integrate_mono fun X _ => point X) (by positivity)).trans ?_
  rw [integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top,norm t ht,mul_left_comm]
  exact mul_le_of_le_one_right bot_le (ENNReal.inv_mul_le_one _)

lemma initialCost_eq {z : Config × Config} (sub : z.2.val ⊆ z.1.val) (p : Period) :
    (initialCost p z:ℝ≥0∞) = z.1.meas p.domain - z.2.meas p.domain := by
  have e (S : Config) : S.meas p.domain = ((p.central S).ncard:ℝ≥0∞) := by
    rw [S.meas_apply p.domain_measurable,inter_comm]
    exact (Measure.count_apply_finite _ (p.central_finite S)).trans
      (congrArg Nat.cast (ncard_eq_toFinset_card _ (p.central_finite S)).symm)
  have h : p.central z.2 ⊆ p.central z.1 := fun _ hx => ⟨sub hx.1,hx.2⟩
  rw [e,e,initialCost,Set.ncard_sdiff h (p.central_finite _),ENNReal.natCast_sub]

lemma initial_cost (s : Schedule r j p) (init : InitialLaw r.a p (initial r p)) :
    expected r 0 p tally ≤
      ENNReal.ofReal (r.a.Cthin*p.area*Real.exp (-r.a.cthin*r.a.β)) := by
  refine le_trans (lintegral_mono_ae ?_) init.2.2.2
  filter_upwards [init.2.2.1] with z hz
  change install r p 0 tally (plain z.2 p) (initialCost p z) ≤ _
  rw [← initialCost_eq hz.1]
  exact (install_const s.η (s.gates _ (Nat.zero_le _)) (s.minL _ (Nat.zero_le _))
    (plain_before hz.2) (f := tally) (c := initialCost p z) (a := (initialCost p z:ℝ≥0∞))
    (fun _ _ _ => rfl)).le

def Balance (r : Run) (i : ℕ) (p : Period) :=
  Normalized r i p ∧
  expected r (i+1) p tally ≤ expected r i p tally +
    ENNReal.ofReal (r.a.C*(r.a.R i:ℝ)^2) * flux r i p

theorem charge_of_balance (c : r.a.Cold) (s : Schedule r j p)
    (init : InitialLaw r.a p (initial r p)) (meas : MeasEvents r j p)
    (thin : r.a.Cthin * Real.exp (-r.a.cthin*r.a.β) ≤ r.a.C * Real.exp (-r.a.c*r.a.β))
    (h : ∀ i < j, Balance r i p ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK i p X →
      rate r i p X t (r.flow i t) ≤ jumpBound r i p) : ChargeBound r j p := by
  let N := fun i => (flux r i p).toReal
  have b (i) (hi : i < j) := flux_bound (h i hi).2 (h i hi).1.1
  have nn (i) : 0 ≤ N i := ENNReal.toReal_nonneg
  refine ⟨N,fun i hi => ⟨nn i,ENNReal.toReal_le_of_le_ofReal
    (jumpBound_nonneg c) (b i hi)⟩,?_⟩
  let F := fun i => r.a.C*(r.a.R i:ℝ)^2*N i
  have k := c.2.1
  have d (i) : 0 ≤ F i := mul_nonneg (by positivity) (nn i)
  have e (i) (hi : i < j) : expected r (i+1) p tally ≤
      expected r i p tally + ENNReal.ofReal (F i) := by
    unfold F N
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ r.a.C*(r.a.R i:ℝ)^2),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b i hi))]
    exact (h i hi).1.2
  have ar := p.area_pos
  have u (l) (hl : l ≤ j) : expected r l p tally ≤
      ENNReal.ofReal (r.a.C*Real.exp (-r.a.c*r.a.β)*p.area + ∑ i ∈ Finset.range l, F i) := by
    induction l with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,add_zero]
      refine (initial_cost s init).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right thin ar.le
    | succ l ih =>
      rw [Finset.sum_range_succ,← add_assoc,ENNReal.ofReal_add
        (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => d _)) (d l)]
      exact (e l hl).trans (add_le_add (ih (Nat.le_of_succ_le hl)) le_rfl)
  rw [total_cost meas]
  exact u j le_rfl

lemma costs (w : Window) : ∀ᶠ a in table w, 3 ≤ a.C ∧
    a.Cthin * Real.exp (-a.cthin*a.β) ≤ a.C * Real.exp (-a.c*a.β) := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct hCt ct hct => ?_
  filter_upwards [knobs_large (by decide : 23 < 26) (max 3 Ct),
    knobs_large (by decide : 24 < 26) ct⁻¹] with h hC hc
  filter_upwards [eventually_ge_atTop (0:ℝ)] with β hb
  intro t _
  have l : (h 24)⁻¹ ≤ ct := by
    simpa using inv_anti₀ (inv_pos.mpr hct) hc.le
  obtain ⟨a,b⟩ := max_le_iff.mp hC.le
  exact ⟨a,mul_le_mul b (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg l) hb))
    (Real.exp_pos _).le (hCt.le.trans b)⟩

theorem stage_rate : Uniform D fun r _ =>
    ∀ i, r.Inflow i → r.Propagated i → ∀ p : Period, r.a.radius i ≤ p.L →
      (∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK i p X →
        rate r i p X t (r.flow i t) ≤ jumpBound r i p) ∧
      (Normalized r i p → flux r i p ≤ ENNReal.ofReal (jumpBound r i p)) := by
  intro w
  filter_upwards [change_size w,costs w] with a size k
  intro ha v c U hu i inf prop p hp
  have g (t) (ht : t ∈ Icc (0:ℝ) 1) (X) (hx : (run a U).sectorOK i p X) :=
    rate_evolving (r := run a U) (j := i) v c ha ⟨fun _ => rfl,rfl⟩ k.1 (central a U i p) inf prop
      (size ha v c U hu) hp hx ht
  exact ⟨g,flux_bound g⟩

theorem dynamics_of_balance (h : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j →
      (∀ i < j, Gates r i ∧ r.Four i ∧ r.Ratio i ∧ r.Inflow i ∧ r.Propagated i) →
      ∀ p, r.reference j p → MeasEvents r j p ∧ FinalDensity r j p ∧ ∀ i < j, Balance r i p) :
    Dynamics D := by
  apply dynamics_of_events
  intro w
  filter_upwards [h w,stage_rate w,costs w,available w] with a f rateBound k av
  intro ha v c U hu j input sp g prev p ref
  obtain ⟨meas,den,bal⟩ := f ha v c U hu j input sp g prev p ref
  have gates (i) (l : i ≤ j) : Gates (run a U) i := by
    rcases l.eq_or_lt with e|e
    · subst i; exact g
    exact (prev i e).1
  have s := schedule v c av sp ref gates fun _ l => (prev _ l).2.1
  have init := initial_law (r := run a U) s.η s.β hu (s.minL 0 (Nat.zero_le _))
  refine ⟨additive_of_measurable meas,den,charge_of_balance c s init meas k.2
    (fun i hi => ⟨bal i hi,?_⟩)⟩
  have hp : a.radius i ≤ p.L := by rw [ref]; exact (av j _ (sp.1 j le_rfl).1).2 _ hi
  obtain ⟨_,_,_,inf,prop⟩ := prev i hi
  exact (rateBound ha v c U hu i inf prop p hp).1

end Orient.Evo
