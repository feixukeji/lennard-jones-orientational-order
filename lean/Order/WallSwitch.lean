import Order.MotionTest

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {m : ℕ}

def linearFee (A : Frames b) (a : Params) (n : ℕ) (i : TestIndex b m) (z : InputVec b) :=
  fderiv ℝ (Mod.penalty (Radial.join n)) (G.operator a i z)
    (G.wallBase A a i + (G.physicalOp A a i-G.operator a i) z)

lemma switch_eq (A : Frames b) (a : Params) (n : ℕ) {I J : Finset (TestIndex b m)}
    (sub : J ⊆ I) (z : InputVec b) :
    G.wallResponse A a n I J z =
      -(∑ i ∈ I, G.linearFee A a n i z) +
        ∑ i ∈ J, (G.fee a n i z + G.linearFee A a n i z) := by
  rw [wallResponse, wallScore, ← sum_sdiff sub, sum_add_distrib]
  unfold linearFee
  ring

lemma switch_bound (A : Frames b) (a : Params) (n : ℕ) (i : TestIndex b m) (z : InputVec b) :
    |G.fee a n i z| + |G.linearFee A a n i z| ≤
      G.strength a n i z * (‖G.operator a i z‖ + ‖G.wallBase A a i‖ +
        ‖(G.physicalOp A a i-G.operator a i) z‖) := by
  have hc := Radial.join_mem n
  have zero : Mod.penalty (Radial.join n) (0 : Vec 4) = 0 := by
    rw [Mod.penalty, norm_zero, Radial.cut, ite_eq_left (by linarith only [hc.1]),
      Radial.flat (by norm_num)]
  have tangent := penalty_tangent n (G.operator a i z) 0
  rw [zero_sub, map_neg, zero, ← sub_eq_add_neg, sub_nonpos] at tangent
  have nn : 0 ≤ G.fee a n i z := Radial.nonneg hc.2 _
  rw [abs_of_nonneg nn, add_assoc, mul_add]
  refine add_le_add (tangent.trans ((le_abs_self _).trans (Mod.penalty_force hc _ _))) ?_
  exact (Mod.penalty_force hc (G.operator a i z) _).trans
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (G.strength_nn a n i z))

lemma switch_integrable (A : Frames b) (a : Params) (n : ℕ) (i : TestIndex b m)
    {μ : Measure (InputVec b)} [IsProbabilityMeasure μ]
    (z2 : MemLp id 2 μ) (str : Integrable (fun z => G.strength a n i z ^ 2) μ) :
    Integrable (G.fee a n i) μ ∧ Integrable (G.linearFee A a n i) μ := by
  have cont : Continuous (G.strength a n i) := by
    have d := Radial.smooth (Radial.join_mem n).2
    exact ((d.continuous_deriv (by norm_num)).add
      ((contDiff_succ_iff_deriv (n := 1)).mp d).2.2.continuous_deriv_one).comp
        (G.operator a i).continuous.norm
  have hs := (memLp_two_iff_integrable_sq cont.aestronglyMeasurable).mpr str
  have image (L : InputVec b →L[ℝ] Vec 4) : MemLp (fun z => ‖L z‖) 2 μ :=
    (L.lipschitzWith.comp_memLp (map_zero L) z2).norm
  have norms : MemLp (fun z => ‖G.operator a i z‖ + ‖G.wallBase A a i‖ +
      ‖(G.physicalOp A a i-G.operator a i) z‖) 2 μ :=
    ((image (G.operator a i)).add (memLp_const ‖G.wallBase A a i‖)).add
      (image (G.physicalOp A a i-G.operator a i))
  have major := hs.integrable_mul norms
  have linear : Continuous (G.linearFee A a n i) := by
    have sm := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).continuous_fderiv
      (by norm_num)
    exact (sm.comp (G.operator a i).continuous).clm_apply
      (continuous_const.add (G.physicalOp A a i-G.operator a i).continuous)
  constructor
  · refine major.mono' (G.fee_bound a n i).1.continuous.aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (G.switch_bound A a n i z)
  refine major.mono' linear.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (G.switch_bound A a n i z)

end Orient.Vib.Pinned.Net
