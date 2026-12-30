import Orient.Evo.Dyn.Base
import Orient.Evo.Dyn.Charge

noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

lemma integral_congr {k : ℕ} {f g : Cloud → ℝ≥0∞}
    (h : ∀ X, Domain p X → (∀ x ∈ X, ∀ i ∈ x.2, i < k) → f X = g X) :
    integrate k p.domain f = integrate k p.domain g := by
  unfold integrate
  refine tsum_congr fun n => ?_
  apply congrArg
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_lb (Fin n) p.domain_measurable)] with x m
  refine Finset.sum_congr rfl fun w _ => h _ ?_ ?_
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact mem_lb.mp m i
  intro z hz i hi
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
  exact (mem_bits.mp hi).choose

lemma eval_one (r : Run) (p : Period) (j : ℕ) : eval r j p 1 = r.Z j p := by
  simp [eval,Run.Z]

theorem initial_mass (s : Schedule r 0 p) (hu : r.a.Thin (r.U 0)) :
    r.Z 0 p = gasMass r p := by
  have e := hu.2.2 p (s.minL 0 le_rfl)
  have t : thinned r.a.w r.a.β r.a.μ r.a.η p (r.U 0) univ = gasMass r p := by
    unfold gasMass
    obtain ⟨J,h₁,h₂,_⟩ := e
    rw [← h₁,← h₂,Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,preimage_univ]
  have id := thin_apply (thin_measurable s hu) (f := 1) measurable_const
  simp only [Pi.one_apply,lintegral_one,mul_one,t] at id
  rw [← eval_one,← zero_install s hu,id]
  apply integral_congr
  intro X d b
  by_cases sep : separated p r.a.η X
  · have e : Before r 0 p X := by
      have z (x) (hx : x ∈ X) (i) (hi : i ∈ x.2) : False := Nat.not_lt_zero _ (b _ hx i hi)
      exact ⟨⟨sep,fun x hx => ⟨d x hx,fun i hi => (z x hx i hi).elim⟩⟩,
        fun x hx i _ => z x hx i⟩
    rw [install_const s.η (s.gates 0 le_rfl) (s.minL 0 le_rfl) e
      (a := 1) (fun _ _ _ => rfl),mul_one]
  simp [base,hard_zero s.η sep]

def instant (r : Run) (j : ℕ) (p : Period) (f : Cloud → ℝ≥0∞) (t : ℝ) :=
  integrate (r.a.topBit j+1) p.domain (fun X => current r j p t X * f X)

lemma instant_zero (η : 0 < r.a.η) (pr : r.Propagated j) (f : Cloud → ℝ≥0∞) :
    instant r j p f 0 = eval r j p f := by
  apply integral_congr
  intro X d b
  by_cases sep : separated p r.a.η X
  · have ok : r.sectorOK j p X := ⟨sep,fun z hz => ⟨d z hz,fun i hi =>
      Nat.le_of_lt_succ (b _ hz i hi)⟩⟩
    simp [current,ok,pr.1]
  have bad : ¬r.sectorOK j p X := fun a => sep a.1
  simp [current,bad,Run.W,hard_zero η sep]

lemma instant_one (t : ℝ) : instant r j p 1 t =
    integrate (r.a.topBit j+1) p.domain (current r j p t) := by simp [instant]

lemma next_mass (s : Schedule r (j+1) p) (tr : Trim r j p) (pr : r.Propagated j)
    (z : Normalized r j p) : r.Z (j+1) p = r.Z j p := by
  rw [← eval_one,eval,← install_density s tr pr,← z 1 (right_mem_Icc.mpr zero_le_one)]
  apply integral_congr
  intro X _ _
  by_cases ok : r.sectorOK j p X
  · rw [install_const s.η (s.gates _ le_rfl) (s.minL _ le_rfl)
      (next_before s.hb ok) (a := 1) (fun _ _ _ => rfl),mul_one]
  simp [current,ok]

lemma constant_mass (η : 0 < r.a.η) (pr : r.Propagated j)
    (fin : ∀ t ∈ Icc (0:ℝ) 1, instant r j p 1 t ≠ ⊤)
    (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun u => (instant r j p 1 u).toReal)
      0 (Icc 0 1) t) : Normalized r j p := by
  let f := fun t => (instant r j p 1 t).toReal
  have m := increasing (d := fun _ => 0) d (fun _ _ => le_rfl)
  have n : MonotoneOn (-f) (Icc (0:ℝ) 1) := increasing (d := fun _ => 0)
    (fun t ht => by have a := (d t ht).neg; rw [neg_zero] at a; exact a) (fun _ _ => le_rfl)
  intro t ht
  have h : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have e : f 0 = f t := le_antisymm (m h ht ht.1) (neg_le_neg_iff.mp (n h ht ht.1))
  have q := congrArg ENNReal.ofReal e
  unfold f at q
  rw [ENNReal.ofReal_toReal (fin _ h),ENNReal.ofReal_toReal (fin _ ht),
    instant_zero η pr,eval_one,instant_one] at q
  exact q.symm

end Orient.Evo.Dyn
