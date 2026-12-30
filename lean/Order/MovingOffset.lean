import Order.ChartSpin

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {N : ℕ} {s : G.Sites} {v : Lattice}

lemma error_step (hl : 0 < l) (hi : l ≤ 1) (a : G.Angles)
    (chart : G.chartAt s (N+1)) (hv : v ∈ ball N) (i : Fin 6) :
    let e := adjust G.ext.layout i (move G.frame v s)
    ‖G.chartError a s (v+eu i) - G.chartError a s v‖^2 ≤
      2*G.fans.mismatch a e ^ 2 + 32*‖G.columnsAt a s v-G.columnsAt a s 0‖^2 := by
  intro e
  let j := move G.frame v s
  have step := G.offset_step chart ((Rec.Fibre.in_ball.mp hv).trans (Nat.le_succ N)) i
    (Rec.Fibre.in_ball.mp (Rec.Fibre.step_mem hv i))
  have inc : G.chartError a s (v+eu i) - G.chartError a s v =
      l • (G.localAxes a s (l⁻¹ • G.fans.step e) - pt (eu i)) := by
    simp only [chartError,Pi.sub_apply,Function.comp_apply]
    rw [sub_sub_sub_comm,← map_sub,step,triPoint_add,add_sub_cancel_left,
      triPoint_smul l (eu i),smul_sub,← map_smul,smul_smul,mul_inv_cancel₀ hl.ne',one_smul]
  have spin : ‖G.localAxes a s (Fans.direction a e) - pt (eu i)‖ ≤
      4*‖G.columnsAt a s v-G.columnsAt a s 0‖ := by
    have dir : G.localAxes a j (Fans.direction a e) = pt (eu i) := G.local_direction a j i
    rw [G.axes_relation a s j,dir]
    refine (turn_bound _ _).trans ?_
    rw [show ‖pt (eu i)‖ = 1 from Rigid.unit_norm i,mul_one]
    have h : |G.siteTurn a s j| ≤ 2*‖G.columnsAt a s v-G.columnsAt a s 0‖ := G.turn_le a s j
    linarith only [h]
  have dist := norm_sub_le_norm_sub_add_norm_sub (G.localAxes a s (l⁻¹ • G.fans.step e))
    (G.localAxes a s (Fans.direction a e)) (pt (eu i))
  rw [← map_sub,LinearIsometryEquiv.norm_map] at dist
  have bound : ‖G.chartError a s (v+eu i) - G.chartError a s v‖ ≤
      G.fans.mismatch a e + 4*‖G.columnsAt a s v-G.columnsAt a s 0‖ := by
    rw [inc,norm_smul,Real.norm_of_nonneg hl.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans (dist.trans (add_le_add le_rfl spin))
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans (add_sq_le.trans_eq (by ring))

end Orient.Vib.Pinned.Net
