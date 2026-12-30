import SunHu.PeriodError

/-! Disintegrate a finite periodic gas into the observation square
and the rest of the period. Only nonnegative integrals occur here. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec SunHu.Unordered
open MeasureTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

variable {p : Powers} {β μ : ℝ} {c : Cell} {Q : Measure Config} {U D : Window}
variable {f g a : Config → ℝ≥0∞}

theorem base_mono (m : ∀ Y : Config, Y.1 ⊆ U.carrier → f Y ≤ g Y) :
    base U.carrier blank f ≤ base U.carrier blank g := by
  apply mass_mono (D:=U) (f:=fun _ x => f (blank.add x)) (g:=fun _ x => g (blank.add x))
  intro k x _ h
  apply m
  simp [Config.add,blank,Set.range_subset_iff,h]

theorem base_add (m : Measurable g) (D : Window) (Y : Config) (f : Config → ℝ≥0∞) :
    base D.carrier Y (fun Z => f Z + g Z) = base D.carrier Y f + base D.carrier Y g :=
  mass_add D (fun _ x => f (Y.add x)) (fun _ x => g (Y.add x))
    (fun _ => m.comp (add_section _ _))

def put (f : Config → ℝ≥0∞) (D : Window) (Y : Config) (w : Density) :=
  mass D (fun k x => w k x * f (Y.add x))

theorem InCell.transfer (data : InCell p β μ c Q) (d : Division c.W U D)
    (mf : Measurable f) (mg : Measurable g) (ma : Measurable a)
    (h : ∀ Y : Config, Y.1 ⊆ U.carrier →
      let w := newD p c.R β μ U Y
      put f D Y w ≤ put g D Y w + put a D Y w) :
    (∫⁻ X, f (X.inn c.W.carrier) ∂Q) ≤
      (∫⁻ X, g (X.inn c.W.carrier) ∂Q) + ∫⁻ X, a (X.inn c.W.carrier) ∂Q := by
  obtain ⟨Z,_,_,applyQ⟩ := data
  let F := weight p c.R β μ c.W
  have m : Measurable F := weight_meas _ _ _ _ _
  have a₁ : Measurable (fun X => F X * f X) := m.mul mf
  have a₂ : Measurable (fun X => F X * g X + F X * a X) :=
    (m.mul mg).add (m.mul ma)
  have a₃ : Measurable (fun X => F X * a X) := m.mul ma
  rw [applyQ _ mf,applyQ _ mg,applyQ _ ma,←mul_add]
  apply mul_le_mul_right
  rw [←base_add a₃ c.W blank (fun X => F X*g X),
    split_base U.borel D.borel d.union d.disjoint blank a₁,
    split_base U.borel D.borel d.union d.disjoint blank a₂]
  apply base_mono (U:=U)
  intro Y sub
  have outside (x) (hx : x ∈ Y.1) := Set.disjoint_left.mp d.disjoint (sub hx)
  have dec := (good_decay p (le_card_load sub)).1
  rw [base_add a₃]
  unfold F
  rw [weight_split _ _ _ _ d outside dec f,weight_split _ _ _ _ d outside dec g,
    weight_split _ _ _ _ d outside dec a,←mul_add]
  exact mul_le_mul_right (h Y sub) _

theorem put_ext {Y : Config} {w : Density} (outside : ∀ z ∈ Y.1, z ∉ D.carrier)
    (f : Config → ℝ≥0∞) (h : f Y ≠ ⊤) :
    put (fun X => f (X.out D.carrier)) D Y w = mass D w * f Y := by
  rw [←mass_mul_const D _ h]
  apply mass_congr
  intro k x _ b
  have e := Config.out_add (S:=Y) (Λ:=D.carrier) (x:=x) b
  rw [fresh_out outside] at e
  simp only [e]




theorem InCell.integrated (data : InCell p β μ c Q) (d : Division c.W U D)
    {A : Set Config} (m : MeasurableSet A)
    {q a : Config → ℝ≥0∞} (mq : Measurable q) (ma : Measurable a)
    (qt : ∀ Y, q Y ≠ ⊤) (atop : ∀ Y, a Y ≠ ⊤)
    (h : ∀ Y : Config, Y.1 ⊆ U.carrier →
      RatioBound D A Y (newD p c.R β μ U Y) (q Y) (a Y)) :
    let z := ∫⁻ X, A.indicator 1 (X.inn c.W.carrier) ∂Q
    let y := ∫⁻ X, q ((X.inn c.W.carrier).out D.carrier) ∂Q
    let e := ∫⁻ X, a ((X.inn c.W.carrier).out D.carrier) ∂Q
    z ≤ y + e ∧ y ≤ z + e := by
  have aq := mq.comp (Config.measurable_out D.borel)
  have aa := ma.comp (Config.measurable_out D.borel)
  have b : Measurable (A.indicator (1 : Config → ℝ≥0∞)) := measurable_one.indicator m
  constructor
  · refine data.transfer d b aq aa ?_
    intro Y sub
    have o (x) (hx : x ∈ Y.1) := Set.disjoint_left.mp d.disjoint (sub hx)
    dsimp only [Function.comp_def]
    rw [put_ext o q (qt Y),put_ext o a (atop Y)]
    exact (h _ sub).1
  · refine data.transfer d aq b aa ?_
    intro Y sub
    have o (x) (hx : x ∈ Y.1) := Set.disjoint_left.mp d.disjoint (sub hx)
    dsimp only [Function.comp_def]
    rw [put_ext o q (qt Y),put_ext o a (atop Y)]
    exact (h _ sub).2

end SunHu.Period

