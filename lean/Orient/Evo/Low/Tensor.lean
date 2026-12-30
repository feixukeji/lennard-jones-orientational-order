import Orient.Evo.Low.Linear

/-! Separate the auxiliary rank in (A.1) from position variables before
differentiation. All rank integrands are finite sums of such products. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Orient.Evo.Low

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive Tensor (x : E) : (ℝ → E → ℝ) → Prop
  | pure {g : ℝ → ℝ} {f : E → ℝ} (hg : Continuous g) (hf : DifferentiableAt ℝ f x) :
      Tensor x (fun t y => g t * f y)
  | add {f g : ℝ → E → ℝ} (hf : Tensor x f) (hg : Tensor x g) :
      Tensor x (fun t y => f t y + g t y)

namespace Tensor
variable {x : E} {f g : ℝ → E → ℝ}

lemma right {u : E → ℝ} (hu : DifferentiableAt ℝ u x) : Tensor x (fun _ y => u y) := by
  simpa using (pure (g := fun _ => 1) continuous_const hu)

lemma mul_pure (h : Tensor x f) {v : ℝ → ℝ} {u : E → ℝ}
    (hv : Continuous v) (hu : DifferentiableAt ℝ u x) :
    Tensor x (fun t y => f t y * (v t * u y)) := by
  induction h with
  | @pure a b ha hb =>
    simp only [mul_mul_mul_comm (a _) (b _) (v _) (u _)]
    exact pure (ha.mul hv) (hb.mul hu)
  | add _ _ i j =>
    simp only [add_mul]
    exact add i j

lemma mul (h : Tensor x f) (t : Tensor x g) : Tensor x (fun p y => f p y * g p y) := by
  induction t with
  | pure a b => exact h.mul_pure a b
  | add _ _ i j =>
    simp only [mul_add]
    exact add i j

lemma sub (h : Tensor x f) (t : Tensor x g) : Tensor x (fun p y => f p y - g p y) := by
  simpa only [mul_neg_one,sub_eq_add_neg] using
    h.add (t.mul (right (u := fun _ => -1) (differentiableAt_const _)))

lemma sum {ι : Type} (I : Finset ι) {F : ι → ℝ → E → ℝ} (h : ∀ i ∈ I, Tensor x (F i)) :
    Tensor x (fun t y => ∑ i ∈ I, F i t y) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact right (differentiableAt_const _)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod {ι : Type} (I : Finset ι) {F : ι → ℝ → E → ℝ} (h : ∀ i ∈ I, Tensor x (F i)) :
    Tensor x (fun t y => ∏ i ∈ I, F i t y) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact right (differentiableAt_const _)
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma continuous (h : Tensor x f) (y : E) : Continuous fun t => f t y := by
  induction h with
  | pure a _ => exact a.mul continuous_const
  | add _ _ i j => exact i.add j

lemma integral (h : Tensor x f) :
    DifferentiableAt ℝ (fun y => ∫ t in Icc (0:ℝ) 1, f t y) x := by
  induction h with
  | @pure a b _ hb =>
    simp only [integral_mul_const]
    exact hb.const_mul _
  | @add u v a b i j =>
    have e (y) := integral_add ((a.continuous y).integrableOn_Icc (a := 0) (b := 1) (μ := volume))
      ((b.continuous y).integrableOn_Icc)
    simp only [e]
    exact i.fun_add j

end Tensor

lemma diff_step (x : ℝ) : DifferentiableAt ℝ step01 x := by
  have h : stepFn = expNegInvGlue := by
    funext t
    simp only [stepFn,expNegInvGlue]
    split_ifs <;> first | rfl | linarith | simp [div_eq_mul_inv]
  have e : step01 = Real.smoothTransition := by unfold step01 Real.smoothTransition; rw [h]
  rw [e]
  exact Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) x

end Orient.Evo.Low
