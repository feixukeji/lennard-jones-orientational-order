import Orient.Evo.Dyn.Increment

/-! The source for the charge is bounded by the successful-attempt part
of the kernel, with the holding term omitted. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

def depart (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (ENNReal.ofReal p.area)⁻¹ * ∫⁻ z in p.domain,
    ∑ A ∈ X.powerset, ∑' f : r.labels j (X \ A),
      let ν : Channel := (z,X \ A,f)
      ENNReal.ofReal (r.old j p ν A * r.cutoff j (r.Zn j p ν)) * r.Zn j p ν

def fee (r : Run) (j : ℕ) := ENNReal.ofReal (r.a.C * (r.a.R j:ℝ)^2)

lemma bill_value (s : Schedule r (j+1) p) {X} (hx : r.sectorOK j p X) (n : ℕ) :
    bill r j p X n = n :=
  install_const s.η (s.gates _ le_rfl) (s.minL _ le_rfl) (next_before s.hb hx)
    (fun _ _ _ => rfl)

lemma bill_refill (s : Schedule r (j+1) p) (sz : ChangeSize r)
    {X : Cloud} (hx : r.sectorOK j p X) (z : Plane) (A : Cloud)
    (v : r.labels j (X \ A)) :
    let ν : Channel := (z,X \ A,v)
    let u := ENNReal.ofReal (r.old j p ν A * r.cutoff j (r.Zn j p ν))
    u * integrate (r.a.topBit j+1) (r.polygon j p ν)
       (fill r p j (bill r j p) ν (0+A.card)) ≤ fee r j * (u * r.Zn j p ν) := by
  intro ν u
  by_cases old : r.old j p ν A = 0
  · simp [u,old]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [Run.Zn,Run.integralAt,← integrate_const_mul _ _ _ _
    (show fee r j ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply integrate_mono
  intro D hd
  unfold fill
  rw [mul_comm (fee r j)]
  by_cases d : r.refill j p ν D = 0
  · simp [d]
  by_cases a : separated p r.a.η (ν.2.1 ∪ D) ∧ Disjoint ν.2.1 D
  · have ok : r.sectorOK j p (ν.2.1 ∪ D) := by
      refine ⟨a.1,fun x h => ?_⟩
      rcases Finset.mem_union.mp h with m|m
      · exact hx.2 _ (Finset.mem_sdiff.mp m).1
      exact ⟨s.refill _ (Nat.lt_succ_self _) _ _ d x m,
        fun i hi => Nat.le_of_lt_succ (hd x m i hi)⟩
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [bill_value s ok,zero_add]
    have t := ENNReal.ofReal_le_ofReal (sz j p ν A D old d)
    rwa [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast,← Nat.cast_add] at t
  simp [Run.gamma,a]

lemma bill_attempt (s : Schedule r (j+1) p) (sz : ChangeSize r)
    {X : Cloud} (hx : r.sectorOK j p X) :
    iterate r j p (bill r j p) 1 X ≤ fee r j * depart r j p X := by
  change (ENNReal.ofReal p.area)⁻¹ * (∫⁻ z in p.domain, atCentre r p j (bill r j p) X 0 z) ≤ _
  rw [depart,mul_left_comm (fee r j)]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← lintegral_const_mul' _ _ (show fee r j ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun z => ?_
  rw [atCentre,bill_value s hx,Nat.cast_zero,mul_zero,zero_add,Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (bill_refill s sz hx z A)

def incomingMass (r : Run) (j : ℕ) (p : Period) (t : ℝ) :=
  integrate (r.a.topBit j+1) p.domain fun X =>
    ENNReal.ofReal (rate r j p X t (r.flow j t)) * current r j p t X

def Exchange (r : Run) (j : ℕ) (p : Period) :=
  ∀ t ∈ Icc (0:ℝ) 1, ENNReal.ofReal (intensity r j p) * instant r j p (depart r j p) t =
    incomingMass r j p t

def source (r : Run) (j : ℕ) (p : Period) (t : ℝ) :=
  intensity r j p * orbit r j p (bill r j p) 1 t

lemma source_le (s : Schedule r (j+1) p) (sz : ChangeSize r) (ex : Exchange r j p)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (source r j p t) ≤ fee r j * incomingMass r j p t := by
  rw [source,ENNReal.ofReal_mul (intensity_nonneg s),← ex t ht,mul_left_comm (fee r j)]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine ENNReal.ofReal_toReal_le.trans ?_
  unfold instant
  rw [← integrate_const_mul _ _ _ _ (show fee r j ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply integrate_mono
  intro X _
  by_cases ok : r.sectorOK j p X
  · rw [mul_left_comm (fee r j)]
    exact mul_le_mul_of_nonneg_left (bill_attempt s sz ok) bot_le
  simp [current,ok]

end Orient.Evo.Dyn
