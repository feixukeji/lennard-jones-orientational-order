import Orient.Flow

/-! §9.1. On a reference period, cancel the scale factors in the charge,
sum over all earlier stages, and compare the defective mass with the full
mass. All estimates are on expectations, with no bound on the number of
successive visits to the same location. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local
open scoped ENNReal
namespace Orient

def Params.Cold (a : Params) :=
  0 < a.β ∧ 0 < a.C ∧ 0 < a.c ∧ 0 < a.c₂ ∧ 0 < a.c₀ ∧
  Real.exp (-a.c*a.β) ≤ 1/2 ∧ (a.C+2*a.C^2)*Real.exp (-a.c*a.β) ≤ 1/a.β ∧
  (∀ i, a.δ i ≤ Real.exp (-a.c*a.β*(i+1))) ∧
  (∀ i, a.logErr i ≤ a.c₂*a.β*(i+1)/2) ∧
  ∀ i : ℕ, ∀ t ∈ Icc a.tlo a.thi, (i:ℝ)+1 ≤ a.M i * LJ.Exp.ell a.w.m a.w.n t

namespace Run
variable (r : Run)

def probBad (j : ℕ) (p : Period) := (r.paths j p).real {x | x.2.2.2 = true}
def charge (j : ℕ) (p : Period) := (∫ x, (x.2.2.1 : ℝ) ∂r.paths j p)/p.area

/-- The first coordinate is the original lift. The second is the final
lift, followed by the total charge and the indicator of H_j. -/
def Coupling (j : ℕ) (p : Period) :=
  let J := r.paths j p
  IsProbabilityMeasure J ∧ J.map Prod.fst = p.gas r.a.w.m r.a.w.n r.a.β r.a.μ ∧
  Integrable (fun x => (x.2.2.1 : ℝ)) J ∧
  (∀ᵐ x ∂J, (p.central x.1 \ p.central x.2.1).ncard +
    (p.central x.2.1 \ p.central x.1).ncard ≤ x.2.2.1 ∧
    (∀ a ∈ x.2.1.val, ∀ b ∈ x.2.1.val, a ≠ b → r.a.η < dist a b) ∧
    (x.2.2.2 = false → ∀ a ∈ x.2.1.val, Good (r.spacing j) (r.a.tol j) x.2.1.val a)) ∧
  (∀ B : Set Config, MeasurableSet B →
    ENNReal.ofReal (J.real {x | x.2.1 ∈ B}) * r.Z j p =
      integrate (r.a.topBit j+1) p.domain (fun X =>
        B.indicator (fun _ => ENNReal.ofReal (r.W j p X)) (p.lift (points X)))) ∧
  r.probBad j p * (r.Z j p).toReal = (r.Zbad j p).toReal

def JumpBounds (j : ℕ) (p : Period) :=
  ∃ jumps cost : ℕ → ℝ, (∀ i < j, 0 ≤ jumps i ∧
    jumps i ≤ r.a.C*r.a.δ i*p.area/(r.a.R i : ℝ)^2 ∧
    cost i ≤ r.a.C*(r.a.R i : ℝ)^2*jumps i) ∧
    r.charge j p ≤ r.a.C*Real.exp (-r.a.c*r.a.β) + (∑ i ∈ Finset.range j, cost i)/p.area

def Lower (j : ℕ) (p : Period) :=
  r.Z j p ≠ ⊤ ∧ Real.exp (r.pressure j - r.a.logErr j) ≤ (r.Z j p).toReal

def Few (j : ℕ) (p : Period) :=
  r.charge j p ≤ 1 / r.a.β ∧
  r.probBad j p ≤ Real.exp (-r.a.c₂*r.a.β/2) ^ j

end Run

lemma delta_sum {a : Params} (cold : a.Cold) (j : ℕ) :
    ∑ i ∈ Finset.range j, a.δ i ≤ 2 * Real.exp (-a.c*a.β) := by
  obtain ⟨_,_,_,_,_,hhalf,_,hδ,_⟩ := cold
  let x := Real.exp (-a.c*a.β)
  have hx : 0 < x := Real.exp_pos _
  have sum : ∑ i ∈ Finset.range j, x^i ≤ 2 := by
    have hh : x ≤ 1/2 := hhalf
    have hn : 0 ≤ ∑ i ∈ Finset.range j, x^i := by positivity
    nlinarith [geom_sum_mul_neg x j, pow_nonneg hx.le j]
  calc
    _ ≤ ∑ i ∈ Finset.range j, x^i*x := Finset.sum_le_sum fun i _ => by
      unfold x
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      convert hδ i using 2
      ring
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right sum hx.le

lemma Period.area_pos (p : Period) : 0 < p.area := by
  have := p.pos
  unfold Period.area
  positivity

/-- Equation (few), including its exponentially small right-hand side. -/
theorem charge_exp {r : Run} {j : ℕ} {p : Period} (cold : r.a.Cold)
    (jump : r.JumpBounds j p) :
    r.charge j p ≤ (r.a.C+2*r.a.C^2)*Real.exp (-r.a.c*r.a.β) := by
  have hd := delta_sum cold j
  obtain ⟨hb,hC,_,_,_,_,he,_⟩ := cold
  obtain ⟨N,cost,h,hcharge⟩ := jump
  have ha := p.area_pos
  have hsum : (∑ i ∈ Finset.range j, cost i)/p.area ≤ r.a.C^2 * ∑ i ∈ Finset.range j, r.a.δ i := by
    rw [div_le_iff₀ ha,Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨_,hn,hc⟩ := h i (Finset.mem_range.mp hi)
    by_cases e : r.a.R i = 0
    · have hδ : 0 ≤ r.a.δ i := by unfold Params.δ Params.polynomial; positivity
      simp only [e,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at hc
      exact hc.trans (by positivity)
    have hR : 0 < (r.a.R i : ℝ) := by positivity
    refine hc.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
    field_simp
  have sum := hsum.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  refine hcharge.trans ?_
  linarith

theorem charge_bound {r : Run} {j : ℕ} {p : Period} (cold : r.a.Cold)
    (jump : r.JumpBounds j p) : r.charge j p ≤ 1/r.a.β :=
  (charge_exp cold jump).trans cold.2.2.2.2.2.2.1

theorem bad_bound {r : Run} {j : ℕ} {p : Period} (cold : r.a.Cold)
    (hp : r.reference j p) (coupling : r.Coupling j p) (rare : r.Rare j) (lo : r.Lower j p) :
    r.probBad j p ≤ Real.exp (-r.a.c₂*r.a.β/2) ^ j := by
  obtain ⟨hb,_,_,h₂,h₀,_,_,_,he,_⟩ := cold
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (rare p hp)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hu
  rw [← Real.exp_nat_mul, ← mul_le_mul_iff_left₀ ((Real.exp_pos _).trans_le lo.2),
    coupling.2.2.2.2.2]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo.2 (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [he j,mul_pos h₂ hb,mul_pos h₀ hb]

theorem few_changes {r : Run} {j : ℕ} {p : Period} (cold : r.a.Cold)
    (hp : r.reference j p) (coupling : r.Coupling j p) (rare : r.Rare j) (lo : r.Lower j p)
    (jump : r.JumpBounds j p) : r.Few j p :=
  ⟨charge_bound cold jump,bad_bound cold hp coupling rare lo⟩

end Orient
