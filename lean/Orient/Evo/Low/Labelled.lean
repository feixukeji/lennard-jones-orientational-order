import Orient.Evo.Pin
import Orient.Evo.Jacobian
import Orient.Evo.Mass
import Orient.Design.Timing

/-! Reduction of the lower bound to the conditioned complete crystal.
The logarithmic budget explicitly accounts for conditioning, the change
of energy and the number of possible labels of the root. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local Filter
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

lemma exit_nonneg {a : Params} (c : a.Cold) (v : a.Valid) (U : Correction)
    (i : ℕ) (p : Period) (X : Cloud) : 0 ≤ (run a U).exitRate i p X := by
  have b : 0 < (run a U).a.β := c.1
  have k : 0 < (run a U).a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply div_nonneg _ (sq_nonneg _)
  apply integral_nonneg
  intro z
  have n : 0 ≤ (run a U).prelim i p z X :=
    Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => le_max_left _ _
  exact div_nonneg (mul_nonneg (mul_nonneg k.le b.le) n) (add_nonneg zero_le_one n)

lemma reference_minL {r : Run} {j : ℕ} {p : Period} (av : Available r.a)
    (sp : r.Spaced j) (ref : r.reference j p) : r.a.minL j ≤ p.L := by
  rw [ref]
  have e := av j _ (sp.1 j le_rfl).1
  cases j with
  | zero => exact e.1
  | succ j => exact e.2 j (Nat.lt_succ_self j)

theorem partition_finite : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j → ∀ p, r.reference j p →
      1 ≤ r.Z j p ∧ r.Z j p ≠ ⊤ := by
  intro w
  filter_upwards [available w] with a av
  intro _ v c U _ j h sp g p ref
  refine ⟨?_,Z_finite v.2.2.1 c.1 h (reference_minL av sp ref) g
    (fun i _ => exit_nonneg c v U i p)⟩
  have z := integrate_empty (a.topBit j+1) p.domain fun X => ENNReal.ofReal ((run a U).W j p X)
  rw [(empty_weight p h).1,ENNReal.ofReal_one] at z
  exact z

abbrev Index (r : Run) (j : ℕ) := Fin (r.a.M j) × Fin (r.a.M j)

def nominal (r : Run) (j : ℕ) (p : Period) (i : Index r j) : Plane :=
  rotP p.angle (triPoint (r.spacing j) (i.1.val,i.2.val))

def crystalLog (r : Run) (j : ℕ) (u : Field (r.a.M j)) :=
  (r.a.M j:ℝ)^2 * (r.a.β*(r.a.μ-LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j)) +
    r.site (r.zeroBit j) (r.spacing j)) - (r.complete j (r.spacing j) (r.a.M j) u).toReal

def crystal (r : Run) (j : ℕ) (u : Field (r.a.M j)) :=
  let M := r.a.M j
  let K := r.complete j (r.spacing j) M
  let c := (M:ℝ)^2 * (r.a.β*(r.a.μ-LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j)) +
    r.site (r.zeroBit j) (r.spacing j) - Real.log r.a.β)
  if K u = ⊤ then 0 else ENNReal.ofReal (Real.exp (c-(K u).toReal-pinEnergy (r.a.R j) u))

def LabelledMass (r : Run) (j : ℕ) (p : Period) :=
  ∃ (F : Field (r.a.M j) → ℝ≥0∞) (C : ℝ≥0∞) (root : Index r j)
    (parent : Index r j → Index r j),
    C ≠ 0 ∧ C ≠ ⊤ ∧ (∀ i, ∃ k : ℕ, parent^[k] i = root) ∧
    ENNReal.ofReal (Real.exp (r.pressure j-r.a.logErr j)) *
      (C * (r.a.M j : ℝ≥0∞)^2) ≤ ∫⁻ u, F u ∧
    ∀ u, F u ≠ 0 →
      let X := physical p (positions r.a.β p.angle (nominal r j p) u)
      separated p r.a.η X ∧
      (∀ i, ‖u i‖ < Real.sqrt r.a.β * (p.L/2)) ∧
      (∀ i, ‖u i-u (parent i)‖ ≤ Real.sqrt r.a.β * (r.a.η/3)) ∧
      ENNReal.ofReal (r.a.β^Fintype.card (Index r j)) * F u ≤ C * ENNReal.ofReal (r.W j p X)

variable {r : Run} {j : ℕ} {p : Period}

private lemma count : Fintype.card (Index r j) = r.a.M j ^ 2 := by
  simp [Index,pow_two]

lemma pinned_weight (hb : 0 < r.a.β) (u : Field (r.a.M j)) {X : Cloud}
    (h : Real.exp (crystalLog r j u - 1) ≤ r.W j p X) :
    ENNReal.ofReal (r.a.β^Fintype.card (Index r j)) * crystal r j u ≤
      ENNReal.ofReal (3*Real.exp (-(pinEnergy (r.a.R j) u))) * ENNReal.ofReal (r.W j p X) := by
  unfold crystal
  dsimp only
  split
  · simp
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (Real.exp_pos _).le) h (Real.exp_pos _).le (by positivity))
  have e : r.a.β ^ Fintype.card (Index r j) =
      Real.exp ((r.a.M j:ℝ)^2 * Real.log r.a.β) := by
    rw [count,← Nat.cast_pow,Real.exp_nat_mul,Real.exp_log hb]
  rw [e,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold crystalLog
  linarith

theorem lower_of_mass (hb : 0 < r.a.β) (hη : 0 < r.a.η)
    (fin : r.Z j p ≠ ⊤) (ev : LabelledMass r j p) : r.Lower j p := by
  obtain ⟨F,C,root,parent,nzC,finC,reach,full,g⟩ := ev
  let T := nominal r j p
  let A := ENNReal.ofReal (r.a.β^Fintype.card (Index r j))
  let H := fun y : Field (r.a.M j) => A * F (displacement r.a.β p.angle T y)
  have good (y : Field (r.a.M j)) (h : H y ≠ 0) :
      separated p r.a.η (physical p y) ∧
      (∀ i, ‖y i-T i‖ < p.L/2) ∧
      (∀ i, ‖y i-y (parent i)-(T i-T (parent i))‖ ≤ r.a.η/3) ∧
      H y ≤ C * ENNReal.ofReal (r.W j p (physical p y)) := by
    let u := displacement r.a.β p.angle T y
    have w := g u (fun e => h (show A * F u = 0 by rw [e,mul_zero]))
    dsimp only at w
    rw [show positions r.a.β p.angle (nominal r j p) u = y from positions_displacement hb _ _ _] at w
    refine ⟨w.1,fun i => ?_,fun i => ?_,?_⟩
    · apply (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr hb)).mp
      rw [← displacement_sub _ p.angle]
      exact w.2.1 i
    · apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hb)).mp
      rw [← displacement_edge _ p.angle]
      exact w.2.2.1 i
    exact w.2.2.2
  let fit : TreeFit p r.a.η H := ⟨root,parent,reach,T,fun y h => (good y h).1,
    fun y h => (good y h).2.1,fun y h => (good y h).2.2.1⟩
  have v := forget fit hη (fun X => C * ENNReal.ofReal (r.W j p X)) (r.a.topBit j+1)
    (fun y => by
      by_cases h : H y = 0
      · exact h.le.trans bot_le
      exact (good y h).2.2.2)
  rw [integrate_const_mul _ _ _ _ finC,count,Nat.cast_pow] at v
  have eq : (∫⁻ y, H y) = ∫⁻ u, F u := by
    have a : A ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have b : A ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold H
    rw [lintegral_const_mul' _ _ b,jacobian hb,← mul_assoc,ENNReal.mul_inv_cancel a b,one_mul]
  rw [eq] at v
  let fac := C*(r.a.M j:ℝ≥0∞)^2
  have pos : 0 < r.a.M j := Nat.zero_lt_of_lt root.1.isLt
  have nz : fac ≠ 0 := mul_ne_zero nzC (by positivity)
  have lt : fac ≠ ⊤ := ENNReal.mul_ne_top finC (by finiteness)
  have lower : ENNReal.ofReal (Real.exp (r.pressure j-r.a.logErr j)) * fac ≤ r.Z j p * fac := by
    refine full.trans (v.trans_eq ?_)
    change (r.a.M j:ℝ≥0∞)^2 * (C * r.Z j p) = _
    unfold fac
    ac_rfl
  have le := (ENNReal.mul_le_mul_iff_left nz lt).mp lower
  have l := ENNReal.toReal_mono fin le
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at l
  exact ⟨fin,l⟩

end Orient.Evo
