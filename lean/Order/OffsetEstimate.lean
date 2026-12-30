import Order.DiscFaces
import Order.FitOffsets

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete Rec.Fibre

def offsetConstant (C : ℝ) := 208*(15552*C+16)

theorem offset_estimate {b : Record} {p : Period} {y : b.Space} {l C : ℝ}
    {f : Fans b p y l} (g : MovingFrame f) (I : Finset (Fin b.free))
    {k : ℕ} (c : ∀ i : ↥I, AtRoot p b y l (8*(↑(2^k:ℕ):ℝ)) i.val)
    (d : ∀ i, DiscFrame (c i) f) (hl : 0 < l)
    (small : ∀ i, (f i).tolerance ≤ 1/100)
    (hc : 0 < C) (rig : Mesh.DiscreteRigidity C) :
    let E := (∑ i, (f i).tolerance^2) + spokeError f g.angle
    ∃ R : ↥I → ℝ, (∀ i, 0 ≤ R i ∧ ∀ v ∈ Concrete.box (2^k), ‖pt v‖ ≤ (2:ℝ)^k →
      ‖(c i).reference ((d i).axes g.angle 0) v - triPoint l v‖ ≤ R i) ∧
      (∑ i, (R i)^2) ≤ offsetConstant C * l^2*((2:ℝ)^k)^3 * E := by
  intro E
  let P (i : ↥I) := discField (c i)
  let B (i : ↥I) := (d i).baseOp g.angle
  let Q := ∑ i, (f i).tolerance^2
  let A := (15552*C+16)*E
  have tol : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have nn : 0 ≤ spokeError f g.angle := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have pE : 0 ≤ E := add_nonneg tol nn
  have pA : 0 ≤ A := by unfold A; positivity
  have root : ∑ i, ‖Mesh.face (P i) 0-B i‖^2 ≤ A := by
    refine (root_faces g I c d (by positivity)).trans ?_
    have eq : E = Q + spokeError f g.angle := rfl
    unfold A
    linarith only [eq,tol,mul_nonneg hc.le pE]
  have cost (j : ℕ) (hj : j ≤ k) :
      C*(∑ i, Mesh.faceSum (2^j) (P i) strain) ≤ ((2:ℝ)^j)^2*A := by
    have h := disc_faces g I c d hl small (n := 2^j) (one_le_pow₀ (by decide))
      (Nat.pow_le_pow_right (by decide) hj)
    push_cast at h
    refine (mul_le_mul_of_nonneg_left h hc.le).trans ?_
    have g : 15552*C*Q ≤ A := by
      have eq : E = Q + spokeError f g.angle := rfl
      unfold A
      linarith only [mul_nonneg hc.le nn,pE,congrArg (C*·) eq]
    exact (le_of_eq (by ring : C*(15552*((2:ℝ)^j)^2*Q) = ((2:ℝ)^j)^2*(15552*C*Q))).trans
      (mul_le_mul_of_nonneg_left g (by positivity))
  obtain ⟨R,point,pay⟩ := Mesh.fit_offsets rig P B pA k root cost
  refine ⟨fun i => l*R i,fun i => ⟨mul_nonneg hl.le (point i).1,?_⟩,?_⟩
  · intro v mv hv
    have e := mul_le_mul_of_nonneg_left ((point i).2 v mv hv) hl.le
    have z : (c i).atIndex 0 = y i.val := chart_origin hl (by positivity) _
    have unpack : (d i).axes g.angle 0 (B i (pt v)) = pt v :=
      ((d i).axes g.angle 0).apply_symm_apply _
    rw [← Real.norm_of_nonneg hl.le,← norm_smul,← ((d i).axes g.angle 0).norm_map,
      smul_sub,smul_sub] at e
    simp only [P,discField_apply,z,smul_inv_smul₀ hl.ne',map_sub,map_smul,unpack] at e
    rw [pt_scale]
    simpa only [DiscChart.reference,DiscChart.patch,id_eq,map_sub,Real.norm_of_nonneg hl.le] using e
  simp only [mul_pow,← mul_sum]
  refine (mul_le_mul_of_nonneg_left pay (sq_nonneg l)).trans_eq ?_
  unfold offsetConstant A
  ring

end Orient.Vib
