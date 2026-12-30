import SunHu.EvoDistance

/-! §9.1. Coupling the successive stages, continuing through arbitrary
bit-refresh kernels with the same locations. The count of differing
locations after all stages is bounded by the full accumulated bill. -/
open LJ LJ.Local MeasureTheory ProbabilityTheory Finset Real Filter
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo
open Cloud

variable {E Z : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]
    [MeasurableEq E] {a : Constants} {β A : ℝ} {i n : ℕ} {W : Window}
    {v : E → Plane} {P : Measure Config} {L : ℝ≥0∞}

theorem Cost.left_meas {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
    (D : Cost B) (x : B) {o : X → B} (m : Measurable o) : Measurable fun y => D.d x (o y) :=
  D.measurable.comp ((measurable_const (a:=x)).prodMk m)

namespace Stage
variable (d : Stage E Z a β A i)

def Pack (d : Stage E Z a β A i) (B : ℝ) :=
  ∀ z c old new, 0 < d.p.u z c old → 0 < d.p.v z c new →
    (old.pts.card:ℝ) + new.pts.card ≤ B*Scale.R β a.B i^2

theorem move_cost {B : ℝ} (pack : d.Pack B) (m : Measurable v) (x : Cloud E) :
    ∀ᵐ y ∂d.K.k x,
      (editCost W).d (locations v x) (locations v y) ≤
        ENNReal.ofReal (B*Scale.R β a.B i^2) := by
  have g : Measurable (fun y => (editCost W).d (locations v x) (locations v y)) :=
    (editCost W).left_meas (locations v x) (loc_meas m)
  apply Cloud.support (P:=fun y => (editCost W).d (locations v x) (locations v y) ≤ ENNReal.ofReal (B*Scale.R β a.B i^2)) d.out x (measurableSet_le g measurable_const)
  intro z c old new eq non
  obtain ⟨a,b⟩ := Profile.jump_support non
  rw [←eq]
  exact (Cloud.replace v W c old new).trans (ENNReal.ofReal_le_ofReal (pack z c old new a b))

theorem extend {B : ℝ} (hb : 0 ≤ B) (pack : d.Pack B) (m : Measurable v)
    (h : Coupled (editCost W) P d.p.law (locations v) L) :
    Coupled (editCost W) P (d.law 1) (locations v)
      (L + ENNReal.ofReal (A * (B*Scale.R β a.B i^2 * d.J))) := by
  have u : B * Scale.R β a.B i^2 * (∫ z, jumps z ∂d.joint) =
      A * (B*Scale.R β a.B i^2*d.J) := by
    unfold J
    have := d.volume
    field_simp
  rw [←u]
  exact h.advance d.K (loc_meas m) (by positivity : 0 ≤ B * Scale.R β a.B i^2)
    (fun x => d.move_cost pack m x)

theorem nonneg : 0 ≤ d.J :=
  div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) d.volume.le

end Stage

def Install (v : E → Plane) (Q Q' : Measure (Cloud E)) :=
  ∃ κ : Kernel (Cloud E) (Cloud E), IsMarkovKernel κ ∧
    Q.bind κ = Q' ∧ ∀ᵐ x ∂Q, ∀ᵐ y ∂κ x, locations v y = locations v x

omit [MeasurableEq E] in
theorem Install.refresh {Q Q' : Measure (Cloud E)}
    (r : Install v Q Q') (m : Measurable v)
    (h : Coupled (editCost W) P Q (locations v) L) :
    Coupled (editCost W) P Q' (locations v) L := by
  obtain ⟨κ,b,rfl,y⟩ := r
  exact h.refresh κ (loc_meas m) (loc_meas m) y

/-- A common mark type can accommodate the finite list of active bits.
The last state includes the marks for the next (unperformed) stage. -/
structure Schedule (E Z : Type) [DecidableEq E] [MeasurableSpace E] [MeasurableEq E]
    [MeasurableSpace Z] (a : Constants) (β A : ℝ) (n : ℕ) (P : Measure Config)
    (W : Window) (v : E → Plane) where
  observe : Measurable v
  pos : 0 < A
  Q : ℕ → Measure (Cloud E)
  D : ℝ
  B : ℝ
  Dnn : 0 ≤ D
  Bnn : 0 ≤ B
  initial : Coupled (editCost W) P (Q 0) (locations v)
    (ENNReal.ofReal (A * (D*exp (-(a.thin*β)))))
  stage : ∀ i : ℕ, i < n → Stage E Z a β A i
  input : ∀ i e, (stage i e).p.law = Q i
  output : ∀ i e, Install v ((stage i e).law 1) (Q (i+1))
  packing : ∀ i e, (stage i e).Pack B

namespace Schedule
variable (s : Schedule E Z a β A n P W v)

def counts (i : ℕ) := if d : i < n then (s.stage i d).J else 0

theorem counts_nn (i : ℕ) : 0 ≤ s.counts i := by
  unfold counts
  split
  · exact Stage.nonneg _
  · exact le_rfl

def bill (j : ℕ) :=
  s.D*exp (-(a.thin*β)) + ∑ i ∈ range j, s.B*Scale.R β a.B i^2*s.counts i

theorem bill_nn (j : ℕ) : 0 ≤ s.bill j :=
  add_nonneg (mul_nonneg s.Dnn (exp_pos _).le)
    (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg s.Bnn (sq_nonneg _)) (s.counts_nn _))

theorem joint (j : ℕ) (le : j ≤ n) :
    Coupled (editCost W) P (s.Q j) (locations v) (ENNReal.ofReal (A*s.bill j)) := by
  induction j with
  | zero => simpa [bill] using s.initial
  | succ i ih =>
    let d := s.stage i le
    have e := ih (Nat.le_of_succ_le le)
    rw [←s.input i le] at e
    have h := (s.output i le).refresh s.observe
      (d.extend s.Bnn (s.packing i le) s.observe e)
    have eq : s.bill (i+1) = s.bill i + s.B*Scale.R β a.B i^2*d.J := by
      rw [bill,bill,sum_range_succ,←add_assoc,show s.counts i = d.J from dite_eq_left le]
    rw [eq,mul_add,ENNReal.ofReal_add (mul_nonneg s.pos.le (s.bill_nn i))
      (mul_nonneg s.pos.le (mul_nonneg (mul_nonneg s.Bnn (sq_nonneg _)) d.nonneg))]
    exact h

def comparisons (lam k c : ℝ) := ∀ i h, (s.stage i h).comparisons lam k c

theorem count_bound {lam k c : ℝ}
    (t : ∀ i : ℕ, ∀ Zo Zn, Channel.Exchanges β (Scale.R β a.B i) lam k c
      (Gain.saving a.c₀ a.c₂ β i) Zo Zn → Zo ≤ exp (-gainAt a β i)*Zn)
    (absorb : exp 1 ≤ a.C * exp (a.rate*β)) (g : s.comparisons lam k c) :
    ∀ i < n, s.counts i ≤ a.C*a.delta β i/Scale.R β a.B i^2 := by
  intro i hi
  rw [counts,dite_eq_left hi]
  exact (s.stage i hi).bound ((s.stage i hi).exchanges (t i) (g i hi)) absorb

end Schedule
end SunHu.Evo

