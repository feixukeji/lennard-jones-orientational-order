import Order.StrideAngle
import Order.MissingSteps
import Order.OffsetSteps

/-! At a fixed position along the path, the map from initial to current
spokes is a permutation. The depth-weighted rotation bound therefore
controls the cost of reading each step in its own frame. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma steps_angle (hl : 0 < l) (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (pin : b.K.Nonempty) (θ : G.Angles) (v : Lattice) (j : ℕ) :
    (∑ s, ‖Fans.direction θ (steps G.frame v j s) - Fans.direction θ s‖) ≤
      j*(2*G.totalTwist θ + 24*b.depth p l y) := by
  induction j with
  | zero => simp [steps]
  | succ j ih =>
    let D (s) := Fans.direction θ s
    let T := steps G.frame v j
    let S := stride G.frame (pathDir v j)
    refine (sum_le_sum (s := univ) fun s _ =>
      norm_sub_le_norm_sub_add_norm_sub (D (S (T s))) (D (T s)) (D s)).trans ?_
    rw [sum_add_distrib,Equiv.sum_comp T (fun s => ‖D (S s) - D s‖),Nat.cast_succ,
      add_mul,one_mul,add_comm]
    exact add_le_add ih (G.stride_angle hl buf ok pin θ _)

lemma step_short (_hl : 0 < l) (hi : l ≤ 1) (e : G.Sites) : ‖G.fans.step e‖ ≤ 2 :=
  ((G.fans e.1).spoke e.2).2.trans (by linarith only [hi])

lemma axis_step_error (hl : 0 < l) (hi : l ≤ 1) (θ : G.Angles) (s t e : G.Sites) :
    ‖G.localAxes θ s (vector G.fans e) - G.localAxes θ t (G.fans.step e)‖ ≤
      ‖vector G.fans e - G.fans.step e‖ + 8*‖Fans.direction θ t - Fans.direction θ s‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G.localAxes θ s (G.fans.step e)) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map,G.axes_relation θ s t]
  refine add_le_add le_rfl ((turn_bound ..).trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul_of_nonneg_left (G.step_short hl hi e) (by positivity :
    0 ≤ 2*|G.siteTurn θ s t|)).trans (by linarith only [G.turn_le θ s t])

lemma offset_axes (hl : 0 < l) (hi : l ≤ 1) (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (pin : b.K.Nonempty) (θ : G.Angles) (v : Lattice) :
    ‖(∑ s, G.chartError θ s v) - ∑ s, (G.transported θ s v - triPoint l v)‖ ≤
      (hex v:ℝ) * (12*b.fixed + 8*hex v*(2*G.totalTwist θ + 24*b.depth p l y)) := by
  let H := 2*G.totalTwist θ + 24*b.depth p l y
  have dn : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have hn : 0 ≤ H := by have := G.totalTwist_nn θ; unfold H; positivity
  let T := steps G.frame v
  let E (j) := (T j).trans (adjust G.ext.layout (pathDir v j))
  let R (s : G.Sites) (j : ℕ) := G.localAxes θ s (vector G.fans (E j s)) -
    G.localAxes θ (T j s) (G.fans.step (E j s))
  have err (j : ℕ) (hj : j ∈ range (hex v)) :
      (∑ s, ‖R s j‖) ≤ 12*b.fixed + 8*hex v*H := by
    refine (sum_le_sum (s := univ) fun s _ => G.axis_step_error hl hi θ s (T j s) (E j s)).trans ?_
    rw [sum_add_distrib,← mul_sum,Equiv.sum_comp (E j)
      (fun e => ‖vector G.fans e - G.fans.step e‖),mul_assoc]
    refine add_le_add (G.missing_steps hl hi buf ok) (mul_le_mul_of_nonneg_left
      ((G.steps_angle hl buf ok pin θ v j).trans ?_) (by norm_num))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) hn
  have eq (s) : G.chartError θ s v - (G.transported θ s v - triPoint l v) =
      ∑ j ∈ range (hex v), R s j := by
    rw [chartError,Pi.sub_apply,Function.comp_apply,sub_sub_sub_cancel_right,
      offset,map_sum,transported,← sum_sub_distrib]
    rfl
  rw [← sum_sub_distrib]
  simp only [eq]
  refine (norm_sum_le ..).trans ((sum_le_sum fun s _ => norm_sum_le _ (R s)).trans ?_)
  rw [sum_comm]
  exact (sum_le_sum err).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

lemma error_short (hl : 0 < l) (hi : l ≤ 1) (θ : G.Angles) (s : G.Sites) (v : Lattice) :
    ‖G.chartError θ s v‖ ≤ 3*hex v := by
  have len (e : G.Sites) : ‖vector G.fans e‖ ≤ 2 := by
    unfold vector
    split
    · exact G.step_short hl hi e
    simp
  have endpt := reach v (hex v) le_rfl
  rw [finish] at endpt
  rw [chartError,Pi.sub_apply,Function.comp_apply]
  refine (norm_sub_le ..).trans ?_
  rw [LinearIsometryEquiv.norm_map,triPoint_smul,norm_smul,Real.norm_of_nonneg hl.le]
  have f : ‖offset G.frame s v‖ ≤ (hex v:ℝ)*2 :=
    (norm_sum_le ..).trans ((sum_le_sum fun _ _ => len _).trans_eq (by
      rw [sum_const,card_range,nsmul_eq_mul]))
  have g : l*‖pt v‖ ≤ hex v := (mul_le_of_le_one_left (norm_nonneg _) hi).trans endpt
  change ‖offset G.frame s v‖ + l*‖pt v‖ ≤ _
  linarith only [f,g]

end Orient.Vib.Pinned.Net
