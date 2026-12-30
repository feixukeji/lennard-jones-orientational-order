import Orient.Evo.Dyn.Outgoing
import Orient.Evo.Dyn.Tally
import Orient.Evo.Dyn.Poisson

/-! Consequences of the scalar weak equations on the iterates of the two
tests used in §9.1: final events and the charge of the current stage. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

def WeakCharge (r : Run) (j : ℕ) (p : Period) :=
  Observable r j p (bill r j p) ∧
    Forward (intensity r j p) (orbit r j p (bill r j p)) (source r j p)

lemma bill_zero (s : Schedule r (j+1) p) (t : ℝ) : orbit r j p (bill r j p) 0 t = 0 := by
  have e (X) : current r j p t X * iterate r j p (bill r j p) 0 X = 0 := by
    by_cases ok : r.sectorOK j p X
    · simp [iterate,bill_value s ok]
    simp [current,ok]
  simp [orbit,instant,integrate,e]

lemma extra_le (s : Schedule r (j+1) p) (sz : ChangeSize r) (pr : r.Propagated j)
    (ex : Exchange r j p) (w : WeakCharge r j p) :
    eval r j p (extra r j p) ≤ fee r j * ∫⁻ t in Icc (0:ℝ) 1, incomingMass r j p t := by
  have k := intensity_nonneg s
  have n (i t) (_ : t ∈ Icc (0:ℝ) 1) : 0 ≤ orbit r j p (bill r j p) i t := ENNReal.toReal_nonneg
  have c : ContinuousOn (source r j p) (Icc 0 1) :=
    continuousOn_const.mul fun t ht => (w.2 1 t ht).continuousWithinAt
  unfold extra
  rw [eval_jump s pr w.1]
  refine (charge_poisson k w.2 n (bill_zero s 1) (fun t ht => mul_nonneg k (n 1 t ht)) c).trans ?_
  rw [← lintegral_const_mul' _ _ (show fee r j ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact setLIntegral_mono' measurableSet_Icc fun t ht => source_le s sz ex ht

def terminalTest (r : Run) (j : ℕ) (p : Period) (B : Set (Config × Bool)) (X : Cloud) :=
  B.indicator (fun _ => (1:ℝ≥0∞)) (p.lift (points X),decide (r.bad j p X))

def Steps (r : Run) (j : ℕ) (p : Period) :=
  ∀ i < j, r.Propagated i ∧ Trim r i p ∧ Normalized r i p

lemma Steps.restrict (w : Steps r (j+1) p) : Steps r j p :=
  fun i hi => w i (Nat.lt_succ_of_lt hi)

lemma mass_eq (s : Schedule r j p) (hu : r.a.Thin (r.U 0)) (w : Steps r j p) :
    r.Z j p = gasMass r p := by
  induction j with
  | zero => exact initial_mass s hu
  | succ j ih =>
    obtain ⟨pr,tr,n⟩ := w j (Nat.lt_succ_self _)
    exact (next_mass s tr pr n).trans (ih s.restrict w.restrict)

lemma gas_ok (s : Schedule r j p) (hu : r.a.Thin (r.U 0)) :
    gasMass r p ≠ 0 ∧ gasMass r p ≠ ⊤ := by
  have l : r.a.Linit ≤ p.L := s.minL 0 (Nat.zero_le _)
  obtain ⟨J,a,b,_⟩ := hu.2.2 p l
  refine ⟨(zero_lt_one.trans_le (raw_positive p _ _ _ _)).ne',?_⟩
  have t := thinned_finite s.η s.β hu l
  unfold gasMass
  rw [← b,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at t
  rwa [← a,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]

theorem density (s : Schedule r j p) (hu : r.a.Thin (r.U 0)) (w : Steps r j p)
    (h : ∀ B : Set (Config × Bool), MeasurableSet B → Trace r p j (terminalTest r j p B)) :
    FinalDensity r j p := by
  intro B hb
  change expected r j p (liftTest (terminalTest r j p B)) * r.Z j p = _
  obtain ⟨a,b⟩ := gas_ok s hu
  rw [trace_eval s hu (fun i hi => ⟨(w i hi).1,(w i hi).2.1⟩) (h B hb),mass_eq s hu w,
    mul_right_comm,ENNReal.inv_mul_cancel a b,one_mul]
  unfold eval
  congr 1
  funext X
  simp only [terminalTest,indicator]
  split <;> simp

theorem balance (s : Schedule r (j+1) p) (hu : r.a.Thin (r.U 0)) (w : Steps r (j+1) p)
    (mj : MeasEvents r j p) (mn : MeasEvents r (j+1) p) (sz : ChangeSize r)
    (ex : Exchange r j p) (wc : WeakCharge r j p) (h : Trace r p j (extra r j p)) :
    Balance r j p := by
  obtain ⟨pr,_,n⟩ := w j (Nat.lt_succ_self _)
  refine ⟨n,?_⟩
  rw [expected_increment s hu (tally_meas mj) (tally_meas mn).1,
    trace_eval s.restrict hu (fun i hi => ⟨(w.restrict i hi).1,(w.restrict i hi).2.1⟩) h]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (extra_le s sz pr ex wc) bot_le).trans_eq ?_
  have q : (gasMass r p)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (gas_ok s hu).1
  rw [mul_left_comm,← lintegral_const_mul' _ _ q,flux,mass_eq s.restrict hu w.restrict]
  rfl

end Orient.Evo.Dyn
