import Orient.Evo.Dyn.Generator
import Orient.Evo.Dyn.Hold

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

def Push (r : Run) (j : ℕ) (p : Period) :=
  ∀ f, Nice r j p f → ∀ t ∈ unitTime,
    ENNReal.ofReal (intensity r j p) * instant r j p (gain r j p f) t =
      instant r j p (fun X => arriving r j p t X * f X) t

variable {r : Run} {j : ℕ} {p : Period} {t : ℝ}

lemma Push.exchange (h : Push r j p) : Exchange r j p := by
  intro t ht
  have e := h _ (Nice.one r j p) t ht
  rw [gain_one] at e
  refine e.trans ?_
  apply integral_congr
  intro X _ _
  by_cases ok : r.sectorOK j p X
  · change current r j p t X * (arriving r j p t X * 1) = _
    rw [arriving,masked,ite_eq_left ok,mul_one,mul_comm]; rfl
  simp [current,ok]

lemma factor_out {g : Fn} {b : ℝ≥0∞} (d : b ≠ ⊤) :
    instant r j p (fun X => b * g X) t = b * instant r j p g t := by
  unfold instant
  rw [← integrate_const_mul _ _ _ _ d]
  exact integral_congr fun X _ _ => mul_left_comm _ _ _

lemma Stage.generator (s : Stage r j p) (h : Push r j p) : Generator r j p := by
  intro f m t ht
  let K := ENNReal.ofReal (intensity r j p)
  let u := fun X => arriving r j p t X * f X
  let v := fun X => leaving r j p X * f X
  have fin : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have a := (s.arrive_nice ht).mul m
  have b := s.leave_nice.mul m
  have e : instant r j p u t + K*instant r j p f t =
      instant r j p v t + K*instant r j p (nextFn r j p f) t := by
    have q : K * instant r j p (gain r j p f) t = instant r j p u t := h _ m t ht
    have g : Borel (fun X => K * gain r j p f X) :=
      fun _ _ _ mx => (s.gain_meas m.meas _ mx).const_mul _
    rw [← q,← factor_out fin,← factor_out fin,← factor_out fin,← s.add_instant g ht,
      ← s.add_instant b.meas ht]
    apply instant_congr
    intro X ok
    rw [s.split_attempt m.meas,mul_add,← mul_assoc K (stay r j p X),
      add_comm (_ * f X) (K * _),← add_assoc]
    have d : K * stay r j p X + leaving r j p X = K := s.stay_exit ok
    calc
      _ = K * gain r j p f X + (K * stay r j p X + leaving r j p X) * f X := by rw [d]
      _ = _ := by ring
  have d := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (s.finite a ht) (ENNReal.mul_ne_top fin (s.finite m ht)),
    ENNReal.toReal_add (s.finite b ht) (ENNReal.mul_ne_top fin (s.finite (s.next_nice m) ht)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,show K.toReal = intensity r j p from
      ENNReal.toReal_ofReal (intensity_nonneg s.s)] at d
  linarith

lemma trace_of_push (b : BitMeas r p) (h : ∀ i < j, Stage r i p ∧ Push r i p)
    {f : Fn} (m : Nice r j p f) : Trace r p j f := by
  induction j generalizing f with
  | zero =>
    intro n
    exact m.meas.test.install b 0 _ (measurable_const (a := points ∅))
      (bare_many measurable_id) (measurable_const (a := (0:ℕ)))
  | succ j ih =>
    obtain ⟨s,q⟩ := h j (Nat.lt_succ_self _)
    exact ⟨s.weak_test (s.generator q) m,ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))
      (s.pull_nice m)⟩

lemma nice_terminal {B : Set (Config × Bool)} (hb : MeasurableSet B) :
    Nice r j p (terminalTest r j p B) := by
  refine ⟨?_,1,by simp,fun _ _ => ?_⟩
  · intro α _ X m
    exact (measurable_const.indicator hb).comp
      ((p.lift_measurable.comp (points_meas m)).prodMk (bad_meas m p r j))
  simp only [terminalTest,indicator]
  split <;> simp

end Orient.Evo.Dyn
