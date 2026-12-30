import Orient.Evo.Reach

/-! From event identities and charge tails to the joint-measure formulation. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local Filter
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

lemma measurable_diff (p : Period) {c d : Output → Config} (hc : Measurable c) (hd : Measurable d) :
    Measurable fun z => (p.central (c z) \ p.central (d z)).ncard := by
  let B := fun z => p.domain \ (d z).val
  have m : Measurable fun z => (c z).meas (B z) :=
    Config.measurable_meas_set hc (B := B) ((measurable_snd p.domain_measurable).diff
      (((hd.comp measurable_fst).prodMk measurable_snd) LJ.Exp.measurableSet_mem))
  have e (z) : ⌊((c z).meas (B z)).toReal⌋₊ = (p.central (c z) \ p.central (d z)).ncard := by
    have hb : MeasurableSet (B z) := p.domain_measurable.diff (d z).measurableSet_carrier
    have eq : B z ∩ (c z).val = p.central (c z) \ p.central (d z) := by
      unfold B Period.central
      ext; simp only [mem_inter_iff,Set.mem_sdiff]; tauto
    have fin : (p.central (c z) \ p.central (d z)).Finite := (p.central_finite _).sdiff
    rw [Config.meas_apply _ hb,eq,Measure.count_apply_finite _ fin,
      ENNReal.toReal_natCast,Nat.floor_natCast,ncard_eq_toFinset_card _ fin]
  exact (funext e) ▸ m.ennreal_toReal.nat_floor

lemma measurable_end (r : Run) (j : ℕ) (p : Period) :
    MeasurableSet {x | ValidEnd r j p x} := by
  have first : Measurable (Prod.fst : Output → Config) := measurable_fst
  have snd : Measurable fun x : Output => x.2.1 := measurable_fst.comp measurable_snd
  have cost : Measurable fun x : Output => x.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have flag : Measurable fun x : Output => x.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have bad : MeasurableSet {x : Output | ∃ a ∈ x.2.1.val, ∃ b ∈ x.2.1.val,
      a ≠ b ∧ dist a b ≤ r.a.η} := by
    refine exists_point snd (exists_point (snd.comp measurable_fst) ?_)
    have a : Measurable fun x : (Output × Plane) × Plane => x.1.2 :=
      measurable_snd.comp measurable_fst
    exact (measurableSet_eq_fun a measurable_snd).compl.inter
      (measurableSet_le (a.dist measurable_snd) measurable_const)
  have fail : MeasurableSet {x : Output | ∃ a ∈ x.2.1.val,
      ¬Good (r.spacing j) (r.a.tol j) x.2.1.val a} :=
    exists_point snd (good_meas (snd.comp measurable_fst) measurable_snd _ _).compl
  have a := measurableSet_le ((measurable_diff p first snd).add (measurable_diff p snd first)) cost
  convert a.inter (bad.compl.inter ((measurableSet_eq_fun flag (measurable_const (a := false))).inter
    fail).compl) using 1
  ext x
  simp [ValidEnd,changes,not_and]

variable {r : Run} {j : ℕ} {p : Period}

theorem paths_support (s : Schedule r j p) (hp : r.a.η < p.L)
    (init : InitialLaw r.a p (initial r p)) (h : Realized r j p) :
    ∀ᵐ x ∂paths r j p, ValidEnd r j p x := by
  rw [ae_iff]
  exact (paths_apply h (show MeasurableSet {x | ¬ValidEnd r j p x}
    from (measurable_end _ _ _).compl)).trans (invalid_null s hp init)

def Additive (r : Run) (j : ℕ) (p : Period) :=
  ∀ B : ℕ → Set Output, (∀ n, MeasurableSet (B n)) → Pairwise (Function.onFun Disjoint B) →
    law r j p (⋃ n, B n) = ∑' n, law r j p (B n)

theorem realize (h : Additive r j p) : Realized r j p := by
  have z : law r j p ∅ = 0 := by
    have e (u : Config × Config) :
        (fun X c => (∅ : Set Output).indicator (fun _ => (1:ℝ≥0∞))
          (p.lift u.1,p.lift (points X),c,decide (r.bad j p X))) = (0:Test) := by
      funext X c; simp
    apply lintegral_eq_zero_of_ae_eq_zero
    refine .of_forall fun u => ?_
    change back r p j (fun X c => (∅ : Set Output).indicator (fun _ => (1:ℝ≥0∞))
      (p.lift u.1,p.lift (points X),c,decide (r.bad j p X))) _ _ = 0
    rw [e,back_zero]; rfl
  exact ⟨Measure.ofMeasurable (fun B _ => law r j p B) z (fun {f} => h f),
    fun B hB => Measure.ofMeasurable_apply B hB⟩

def tail (n : ℕ) := {x : Output | n < x.2.2.1}

lemma tail_meas (n : ℕ) : MeasurableSet (tail n) :=
  measurableSet_lt measurable_const (measurable_fst.comp (measurable_snd.comp measurable_snd))

lemma tail_integral (h : Realized r j p) :
    (∫⁻ x, ENNReal.ofReal (x.2.2.1:ℝ) ∂paths r j p) = ∑' n, law r j p (tail n) := by
  have e (x : Output) : ENNReal.ofReal (x.2.2.1:ℝ) =
      ∑' n, (tail n).indicator (1 : Output → ℝ≥0∞) x := by
    rw [tsum_eq_sum (s := Finset.range x.2.2.1)
      (fun n hn => indicator_of_notMem
        (show x ∉ tail n from mt Finset.mem_range.mpr hn) (1 : Output → ℝ≥0∞))]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))
      (fun n hn => indicator_of_mem (show x ∈ tail n from Finset.mem_range.mp hn) _)]
    simp
  simp only [e]
  rw [lintegral_tsum (fun n => (measurable_one.indicator (tail_meas n)).aemeasurable)]
  exact tsum_congr fun n => (lintegral_indicator_one (tail_meas n)).trans (paths_apply h (tail_meas n))

def FinalDensity (r : Run) (j : ℕ) (p : Period) :=
  ∀ B : Set (Config × Bool), MeasurableSet B →
    law r j p {x | (x.2.1,x.2.2.2) ∈ B} * r.Z j p =
    integrate (r.a.topBit j+1) p.domain (fun X =>
      B.indicator (fun _ => ENNReal.ofReal (r.W j p X))
        (p.lift (points X),decide (r.bad j p X)))

def ChargeBound (r : Run) (j : ℕ) (p : Period) :=
  ∃ jumps : ℕ → ℝ, (∀ i < j, 0 ≤ jumps i ∧
      jumps i ≤ r.a.C*r.a.δ i*p.area/(r.a.R i : ℝ)^2) ∧
    (∑' n, law r j p (tail n)) ≤ ENNReal.ofReal
      (r.a.C*Real.exp (-r.a.c*r.a.β)*p.area +
        ∑ i ∈ Finset.range j, r.a.C*(r.a.R i:ℝ)^2*jumps i)

theorem coupling (s : Schedule r j p) (hc : 0 < r.a.C) (hp : r.a.η < p.L)
    (init : InitialLaw r.a p (initial r p)) (a : Additive r j p)
    (endLaw : FinalDensity r j p) (cost : ChargeBound r j p)
    (e : r.paths j p = paths r j p) : r.Coupling j p ∧ r.JumpBounds j p := by
  have h := realize a
  obtain ⟨prob,fst⟩ := paths_fst s init h
  have nn : 0 ≤ᵐ[paths r j p] fun x => (x.2.2.1:ℝ) := .of_forall fun _ => Nat.cast_nonneg _
  have m : Measurable fun x : Output => (x.2.2.1:ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  obtain ⟨N,b,u⟩ := cost
  rw [← tail_integral h] at u
  have ok : Integrable (fun x => (x.2.2.1:ℝ)) (paths r j p) :=
    ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal nn).mpr (u.trans_lt ENNReal.ofReal_lt_top)⟩
  constructor
  · unfold Run.Coupling Run.probBad
    rw [e]
    refine ⟨prob,fst,ok,paths_support s hp init h,?_,?_⟩
    · intro B hB
      have meas : MeasurableSet {x : Output | x.2.1 ∈ B} :=
        (measurable_fst.comp measurable_snd) hB
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),paths_apply h meas]
      exact endLaw (Prod.fst ⁻¹' B) (measurable_fst hB)
    have meas : MeasurableSet {x : Output | x.2.2.2 = true} :=
      measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_const
    have g := endLaw {x | x.2 = true} (measurableSet_eq_fun measurable_snd measurable_const)
    rw [measureReal_def,paths_apply h meas,← ENNReal.toReal_mul]
    apply congrArg ENNReal.toReal
    simpa only [Run.Zbad,indicator,mem_ofPred_eq,decide_eq_true_eq] using g
  · let f := fun i => r.a.C*(r.a.R i:ℝ)^2*N i
    refine ⟨N,f,fun i hi => ⟨(b i hi).1,(b i hi).2,le_rfl⟩,?_⟩
    have z : 0 ≤ ∑ i ∈ Finset.range j, f i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (b _ (Finset.mem_range.mp hi)).1
    have ar := p.area_pos
    rw [Run.charge,e,integral_eq_lintegral_of_nonneg_ae nn ok.1,div_le_iff₀ ar,
      add_mul,div_mul_cancel₀ _ ar.ne']
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity) z) u

end Orient.Evo
