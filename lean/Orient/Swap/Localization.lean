import Orient.Swap.Finite
import Orient.Swap.Pin

/-! §6: separate the analytic and geometric estimates that are still
needed from the conclusions about the integrals. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}

def Smooth (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  ∀ A, separated p r.a.η (ν.2.1 ∪ A) → Disjoint ν.2.1 A →
    (∀ x ∈ A, x.1 ∈ r.polygon j p ν) → (∃ B, 0 < r.old j p ν B) →
    |r.smooth j p (ν.2.1 ∪ A) - r.smooth j p ν.2.1 - r.localH j p ν A| ≤ r.a.margin j

def Fill (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  (∃ A, 0 < r.old j p ν A) →
    ENNReal.ofReal (Real.exp (-r.refillCost j)) ≤ r.Zn j p ν

def Cover (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  ∀ A : Cloud, (∀ x ∈ A, x.1 ∈ r.polygon j p ν ∧ ∀ k ∈ x.2, k ≤ r.a.topBit j) →
    0 < r.old j p ν A * r.gamma j p ν A →
    ∃ u D, sewing r.a j (r.spacing j) p ν true false A u D

def Ends (r : Run) (j : ℕ) (p q : Period) (ν : Channel) :=
  let R := r.a.R j
  ∃ (G : Patch → ℝ) (L : Bool → Cloud → Patch → ℝ) (B : Bool → Patch → ℝ),
    ∀ e ∈ r.seams j p ν,
      let ann := Run.mask (fun n => R ≤ n ∧ n < 5*R) e.field
      let innerEnd := Run.mask (· < 2*R) e.field
      let outerEnd := Run.mask (fun n => 9*R ≤ 2*n) e.field
      let mid := r.middle j p ν ann
      (∀ z ∈ mid, z ∈ Ico (0:ℝ) 1) ∧
      |(-r.logWeight j p q ν e) - (G ann + (mid.map (fun z => (wall z).toReal)).sum +
        L e.oldCore e.core innerEnd + B e.periodic outerEnd)| ≤ r.a.margin j

lemma split (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (cov : Cover (run a U) j p ν) (ends : Ends (run a U) j p q ν) :
    (run a U).Split j p q ν := by
  let r := run a U
  constructor
  · intro A hx h
    obtain ⟨u,D,s⟩ := cov A hx h
    have o : 0 ≤ r.old j p ν A := old_nonneg a r.spacing j p ν A
    have g : 0 ≤ r.gamma j p ν A := (gamma_range ..).1
    exact ⟨⟨true,false,D,A,u,(supplied (a.R j) true false).card⟩,
      ⟨s,rfl,pos_of_mul_pos_right h o,pos_of_mul_pos_left h g⟩,rfl,rfl,rfl⟩
  obtain ⟨G,L,B,eq⟩ := ends
  refine ⟨G,L,B,fun e he => ⟨?_,?_,?_,eq e he⟩⟩
  · intro hp
    have h := he.2.2
    simp only [hp,Bool.false_eq_true,↓reduceIte] at h
    refine ⟨h.1,fun ho => ?_⟩
    simp only [ho,Bool.false_eq_true,↓reduceIte] at h
    exact h.2
  · intro ht ho
    have h := he.2.2
    have t := torus_eq (r := r) (p := p) (ν := ν) ref ha
    simp only [ht,ho,↓reduceIte] at h
    rw [← t]
    exact h.2
  intro ht hi
  have h := he.2.2
  simp only [ht,hi,Bool.false_eq_true,↓reduceIte] at h
  exact h

def LocalEstimates (r : Run) (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν →
    Smooth r j p ν ∧ Fill r j p ν ∧
    (0 < r.Zo j p ν → Cover r j p ν ∧
      ∀ q : Period, r.reference j q → q.angle = r.fitAngle j p ν → Ends r j p q ν)

theorem four (n : Numeric a) (v : a.Valid) (c : a.Cold) (scale : PinScale a)
    (hi : (run a U).Input j) (sp : (run a U).Spaced j)
    (est : LocalEstimates (run a U) j) : (run a U).Four j := by
  intro p hp ν ok
  obtain ⟨zo,zn⟩ := finite_both n v c hi ok
  obtain ⟨smooth,fill,sel⟩ := est p hp ν ok
  obtain ⟨op,ip⟩ := compare ok
  refine ⟨zo,zn,smooth,fill,fun pos => ⟨op,ip,fun q ref ha => ?_⟩⟩
  obtain ⟨cover,ends⟩ := sel pos
  have pin := fun X (h : separated q a.η X) =>
    pin_bound (p := p) (ν := ν) n c v scale sp ref ha h
  exact ⟨split ref ha cover (ends q ref ha),pin,forget v.2.2.1 pin⟩

theorem localization_of_estimates
    (h : Charts → Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j →
      FreeEnergy r j → LocalEstimates r j) : Localization D := by
  intro ch w
  filter_upwards [pin_scale w,h ch w] with a hs he
  intro n v c U hu j hi sp gates fe
  exact four n v c hs hi sp (he n v c U hu j hi sp gates fe)

end Orient.Swap
