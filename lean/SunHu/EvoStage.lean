import SunHu.EvoLocal
import SunHu.EvoTilt
import SunHu.Assembly

/-! From strip exchanges to a genuine finite-volume jump law.
All dependence on the radius, inverse temperature and area is explicit. -/
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo
open Cloud

def errorAt (a : Constants) (β : ℝ) (i : ℕ) :=
  a.E*β/Scale.R β a.B i^2

def gainAt (a : Constants) (β : ℝ) (i : ℕ) :=
  Gain.saving (a.c₀/2) (a.c₂/2) β i

def load (a : Constants) (β area : ℝ) (i : ℕ) :=
  a.C*Scale.size β a.B i^a.power*area/Scale.R β a.B i^2

def boundAt (a : Constants) (β area : ℝ) (i : ℕ) :=
  exp (2*errorAt a β i-gainAt a β i)*load a β area i

theorem load_pos (a : Constants) {β area : ℝ} (t : 1 ≤ β) (u : 0 < area) (i : ℕ) :
    0 < load a β area i := by
  have b := zero_lt_one.trans_le t
  have c := a.cost
  have s := zero_lt_one.trans_le (Scale.size_ge a.growth t i)
  have r := (sq_pos_of_pos b).trans_le (Scale.lower a.growth β i)
  unfold load; positivity

/-- This comparison needs only the fixed factor exp 1 from the
tilted counting process. The rate term in (8.3) is unused slack. -/
theorem compare_delta (a : Constants) {β area : ℝ} (t : 1 ≤ β) (u : 0 < area)
    (absorb : exp 1 ≤ a.C*exp (a.rate*β)) (i : ℕ) :
    exp 1 * boundAt a β area i / area ≤ a.C*a.delta β i / Scale.R β a.B i^2 := by
  have b := zero_lt_one.trans_le t
  have s := zero_lt_one.trans_le (Scale.size_ge a.growth t i)
  have c := a.cost
  have r := (sq_pos_of_pos b).trans_le (Scale.lower a.growth β i)
  have e : a.delta β i =
      a.C*Scale.size β a.B i^a.power*(exp (a.rate*β)*exp (2*errorAt a β i-gainAt a β i)) := by
    rw [Constants.delta,Scale.incoming,←exp_add,errorAt,gainAt,Gain.saving]
    ring_nf
  rw [e,boundAt,load]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right absorb
    (by positivity : 0 ≤ exp (2*errorAt a β i-gainAt a β i) *
      (a.C*Scale.size β a.B i^a.power*area/Scale.R β a.B i^2))) u.le).trans
  exact le_of_eq (by field_simp)

variable {E Z : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]
    [MeasurableEq E] {a : Constants} {β area : ℝ} {i : ℕ}

/-- The hypotheses use total preliminary selection mass, independently
of all new logarithmic weights. No bound on a resulting jump count is
part of these hypotheses. -/
structure Stage (E Z : Type) [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]
    (a : Constants) (β area : ℝ) (i : ℕ) where
  p : Profile E Z
  [prob : IsProbabilityMeasure p.law]
  temp : 1 ≤ β
  volume : 0 < area
  reg : p.Regular (errorAt a β i)
  outBound : ℝ
  positive : 0 < outBound
  exits : ∀ x, (∫⁻ z, p.exposure p.u x z ∂p.centres) ≤ ENNReal.ofReal outBound
  labels : ∀ x, (∫⁻ z, p.exposure p.v x z ∂p.centres) ≤ ENNReal.ofReal (load a β area i)

attribute [instance] Stage.prob
namespace Stage
variable (d : Stage E Z a β area i)

omit [MeasurableEq E] in
theorem out : Bounded d.p.mother (group d.p.centres d.p.out) d.outBound := d.reg.outgoing d.positive d.exits
def K := d.out.rate
def law := d.K.law d.p.law
def joint := d.K.trace d.p.law 1
def J := (∫ y, jumps y ∂d.joint)/area

theorem initial : d.joint.map Prod.fst = d.p.law :=
  d.K.first d.p.law zero_le_one

theorem terminal : d.joint.map last = d.law 1 := rfl

instance joint_prob : IsProbabilityMeasure d.joint := d.K.trace_prob _ zero_le_one

theorem solves : Forward d.p.law d.K d.law := d.K.law_forward _

theorem exit_eq (x) : d.K.exit x = d.p.total x := by
  rw [K,d.out.exit,d.reg.out_mass]
  rfl

def Good := d.p.GainAt (gainAt a β i)

variable (g : d.Good)

omit [MeasurableEq E] in
theorem back (g : d.Good) : Bounded d.p.mother (group d.p.centres d.p.back)
    (boundAt a β area i) := d.reg.incoming g (load_pos a d.temp d.volume i) d.labels
def R (g : d.Good) := (d.back g).rate

theorem dual (g : d.Good) : Dual d.p.law d.K (d.R g) := d.p.dual d.out (d.back g)

theorem density (g : d.Good) {t : ℝ} (ht : 0 ≤ t) :
    d.law t = d.p.law.withDensity
      (fun x => ENNReal.ofReal (exp ((d.R g).adjust d.K t x - t*d.p.total x))) := by
  rw [law,(d.dual g).marginal ht]
  apply congrArg _
  funext x
  rw [← d.exit_eq,← (d.R g).density_exp d.K ht]

theorem bound (g : d.Good) (absorb : exp 1 ≤ a.C*exp (a.rate*β)) :
    d.J ≤ a.C * a.delta β i / Scale.R β a.B i^2 := by
  apply le_trans _ (compare_delta a d.temp d.volume absorb i)
  have e := (d.dual g).count_from_initial zero_le_one
  rw [mul_one] at e
  exact div_le_div_of_nonneg_right e d.volume.le

def comparisons (lam K c : ℝ) :=
  ∀ z x, Channel.Exchanges β (Scale.R β a.B i) lam K c
    (Gain.saving a.c₀ a.c₂ β i) (d.p.Zo z x) (d.p.Zn z x)

omit [MeasurableEq E] in
theorem exchanges {lam K c : ℝ}
    (r : ∀ Zo Zn, Channel.Exchanges β (Scale.R β a.B i) lam K c
      (Gain.saving a.c₀ a.c₂ β i) Zo Zn → Zo ≤ exp (-gainAt a β i)*Zn)
    (v : d.comparisons lam K c) : d.Good :=
  fun z x => r _ _ (v z x)

theorem after_exchanges (a : Constants) {lam k c : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c)
    (small : k*Strips.total*lam^2 ≤ a.c₀/2) :
    ∀ᶠ β : ℝ in atTop, ∀ (i : ℕ) (area : ℝ) (d : Stage E Z a β area i),
      exp 1 ≤ a.C*exp (a.rate*β) → d.comparisons lam k c →
      d.J ≤ a.C * a.delta β i / Scale.R β a.B i^2 := by
  filter_upwards [Channel.select a.growth hk hc a.gain small] with β H i A d t v
  exact d.bound (d.exchanges (H i) v) t

end Stage
end SunHu.Evo

