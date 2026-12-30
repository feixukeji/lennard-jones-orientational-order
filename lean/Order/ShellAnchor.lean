import Order.ShellPrediction

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

theorem shell_anchor {a : Params} {i : ℕ} {l θ : ℝ} {c t : Plane} {P : Patch}
    (hr : 1000000 ≤ a.R i) (hl : 0 < l) (le : l ≤ 1) (small : a.cz ≤ l)
    (size : 10^8 ≤ a.cz*a.R i) (loc : ‖t-c‖ ≤ 2*l)
    (close : ∀ v, walkZone (a.R i) v →
      ‖P v-idealMotion t θ l v‖ ≤ a.cz*a.R i/1000000) :
    anchor a i c P := by
  let v : Lattice := (2*(a.R i:ℤ),0)
  have rv : rad v = 2*a.R i := by simp only [v,rad]; omega
  have rn : rad (-v) = 2*a.R i := by
    simp only [v,rad,Prod.fst_neg,Prod.snd_neg]
    omega
  have hit {x : Lattice} (r : rad x = 2*a.R i) :
      x ∈ patch (a.R i) true ∧ walkZone (a.R i) x ∧ ‖P x-c‖ ≤ 20*a.R i := by
    have zone : walkZone (a.R i) x := zone_walk hr (by unfold ringZone; omega)
    refine ⟨Swap.in_patch (by omega) (by omega),zone,?_⟩
    refine (sample_band hr hl small loc zone (close x zone)).2.trans ?_
    exact (mul_le_of_le_one_right (by positivity) le).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  obtain ⟨mv,zv,dv⟩ := hit rv
  obtain ⟨mn,zn,dn⟩ := hit rn
  refine ⟨v,mv,mn,dv,dn,?_⟩
  have cancel : idealMotion t θ l v + idealMotion t θ l (-v) = (2:ℝ) • t := by
    unfold idealMotion
    rw [add_add_add_comm,← map_add,← triPoint_add,add_neg_cancel,triPoint_zero,map_zero,
      add_zero,two_smul]
  have both := (norm_add_le _ _).trans (add_le_add (close v zv) (close (-v) zn))
  rw [sub_add_sub_comm,cancel] at both
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((2:ℝ) • t) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num),discRadius]
  linarith only [both,loc,le,size]

end Orient.Rec
