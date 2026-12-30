import SunHu.Window

/-! §1.1. Cyclic consecutive spokes are tested on the whole 1.3ℓ-neighbourhood.
The six radial and six peripheral bonds use the same squared-length tolerance. -/
open LJ LJ.Local MeasureTheory Set
open scoped ComplexConjugate ENNReal Classical
noncomputable section
namespace SunHu

def ray (v : Plane) := Complex.arg (toC v)
def inArc (u v w : ℝ) :=
  (u < v ∧ u < w ∧ w < v) ∨ (v < u ∧ (u < w ∨ w < v))

def lengthOK (l q : ℝ) (v : Plane) := |‖v‖^2/l^2-1| ≤ q

/-- Remove the centre. On the remaining six points test the counterclockwise
successor relation using the circular order of arguments. -/
def regular (l q : ℝ) (s : Finset Plane) : Prop :=
  (s.card : ℝ) = 6 ∧ ∀ x ∈ s, lengthOK l q x ∧ ∀ y ∈ s,
    x = y ∨ (ray x ≠ ray y ∧
      ((∀ z ∈ s, ¬inArc (ray x) (ray y) (ray z)) → lengthOK l q (y-x)))

def good (l q : ℝ) (S : Config) := regular l q ((ringWindow l).points S)
def unitBond (v : Plane) := toC v / (‖toC v‖ : ℂ)
def sixth (v : Plane) := unitBond v ^ 6
def starMark (l q : ℝ) (s : Finset Plane) : ℂ :=
  if regular l q s then (∑ x ∈ s, sixth x)/6 else 0

def b (l q : ℝ) (X : Config) (x : Plane) : ℂ :=
  starMark l q ((ringWindow l).points (X.shift (-x)))

theorem norm_unitBond (v : Plane) : ‖unitBond v‖ ≤ 1 := by
  rw [unitBond,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

theorem norm_sixth (v : Plane) : ‖sixth v‖ ≤ 1 := by
  rw [sixth,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_unitBond v)

theorem norm_b (l q : ℝ) (X : Config) (x : Plane) : ‖b l q X x‖ ≤ 1 := by
  unfold b starMark
  split
  next h =>
    have c := h.1
    rw [norm_div]
    norm_num
    rw [div_le_iff₀ (by norm_num),one_mul]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun y _ => norm_sixth y)).trans
    simpa using c.le
  next => simp

theorem meas_ray : Measurable ray := Complex.measurable_arg.comp measurable_toC
theorem meas_sixth : Measurable sixth :=
  (measurable_toC.div measurable_toC.norm.complex_ofReal).pow_const _

section
variable {α : Type*} [MeasurableSpace α]

theorem arc_meas {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {x | inArc (f x) (g x) (h x)} :=
  ((measurableSet_lt hf hg).inter ((measurableSet_lt hf hh).inter
    (measurableSet_lt hh hg))).union
    ((measurableSet_lt hg hf).inter ((measurableSet_lt hf hh).union (measurableSet_lt hh hg)))

theorem length_meas {f : α → Plane} (hf : Measurable f) (l q : ℝ) :
    MeasurableSet {x | lengthOK l q (f x)} :=
  measurableSet_le (continuous_abs.measurable.comp (((hf.norm.pow_const (2:ℕ)).div_const (l^2)).sub_const 1)) measurable_const

theorem edge_meas {c : α → Config} {x y : α → Plane}
    (hc : Measurable c) (hx : Measurable x) (hy : Measurable y) (l q : ℝ) :
    MeasurableSet {r | x r = y r ∨ (ray (x r) ≠ ray (y r) ∧
      ((∀ z ∈ (ringWindow l).points (c r), ¬inArc (ray (x r)) (ray (y r)) (ray z)) →
       lengthOK l q (y r-x r)))} := by
  have a := (ringWindow l).all (hc)
    (R:=fun r z => ¬inArc (ray (x r)) (ray (y r)) (ray z))
    (arc_meas (meas_ray.comp (hx.comp measurable_fst))
      (meas_ray.comp (hy.comp measurable_fst)) (meas_ray.comp measurable_snd)).compl
  simp_rw [imp_iff_not_or] at a ⊢
  exact (measurableSet_eq_fun hx hy).union
    ((measurableSet_eq_fun (meas_ray.comp hx) (meas_ray.comp hy)).compl.inter
      (a.compl.union (length_meas (hy.sub hx) l q)))

end

theorem good_meas (l q : ℝ) : MeasurableSet {S | good l q S} := by
  apply (measurableSet_eq_fun (ringWindow l).measurable_card (measurable_const (a:=(6:ℝ)))).inter
  apply (ringWindow l).all measurable_id
  apply (length_meas measurable_snd l q).inter
  apply (ringWindow l).all measurable_fst
  exact edge_meas (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd l q

theorem mark_meas (l q : ℝ) : Measurable (fun S => starMark l q ((ringWindow l).points S)) := by
  exact Measurable.ite (good_meas l q)
    (((ringWindow l).measurable_sum (meas_sixth.comp measurable_snd)).div_const 6) measurable_const

theorem b_meas (l q : ℝ) : Measurable (Function.uncurry (b l q)) :=
  (mark_meas l q).comp (Config.measurable_shift.comp (measurable_fst.prodMk measurable_snd.neg))

def h (l q : ℝ) (X : Config) : ℂ := ∑ x ∈ (tile 1).points X, b l q X x
def N (X : Config) : ℝ := ((tile 1).points X).card
def obs (f : Config → ℂ) (y : Plane) (X : Config) := f (X.shift (-y))
def countC (X : Config) : ℂ := N X

theorem meas_h (l q : ℝ) : Measurable (h l q) := (tile 1).measurable_sum (b_meas l q)
theorem meas_N : Measurable N := (tile 1).measurable_card
theorem meas_countC : Measurable countC := meas_N.complex_ofReal

theorem norm_h (l q : ℝ) (X : Config) : ‖h l q X‖ ≤ N X := by
  apply (norm_sum_le _ _).trans
  simpa [N] using Finset.sum_le_sum
    (s:=(tile 1).points X) (fun x _ => norm_b l q X x)

theorem count_nonneg (X : Config) : 0 ≤ N X := Nat.cast_nonneg _

theorem N_eq (S : Config) : N S = (S.meas (Local.square 0 1)).toReal := by
  change _ = (S.meas (tile 1).carrier).toReal
  rw [Window.card, ENNReal.toReal_natCast]; rfl

end SunHu
