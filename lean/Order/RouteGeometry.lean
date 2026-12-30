import Orient.Rec.Fibre.Hex
import Orient.Vib.Gra.Coefficient

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib
open Concrete

theorem route_steps (v : Lattice) :
    ∃ s : ℕ → Fin 6, (∑ j ∈ range (hex v), eu (s j)) = v ∧
      ∀ j ≤ hex v, ‖pt (∑ i ∈ range j, eu (s i))‖ ≤ (j:ℝ) := by
  have route (n : ℕ) (w : Lattice) (hw : hex w = n) :
      ∃ s : ℕ → Fin 6, (∑ j ∈ range n, eu (s j)) = w := by
    induction n generalizing w with
    | zero => exact ⟨fun _ => 0,by simp [Rec.Fibre.hex_zero hw]⟩
    | succ n ih =>
      obtain ⟨u,hu,i,step⟩ := Rec.Fibre.predecessor hw
      have lower := Rec.Fibre.hex_add u (eu i)
      rw [← step,hw,Rigid.hex_one.mpr ⟨i,rfl⟩] at lower
      have len := le_antisymm (Rec.Fibre.in_ball.mp hu) (Nat.le_of_succ_le_succ lower)
      obtain ⟨s,hs⟩ := ih u len
      refine ⟨Function.update s n i,?_⟩
      rw [sum_range_succ,Function.update_self,step,← hs]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_range.mp hj).ne]
  obtain ⟨s,hs⟩ := route _ v rfl
  have bound (j : ℕ) : ‖pt (∑ i ∈ range j, eu (s i))‖ ≤ (j:ℝ) := by
    induction j with
    | zero => simp [pt,triPoint_zero]
    | succ j ih =>
      rw [sum_range_succ,pt,triPoint_add,Nat.cast_succ]
      exact (norm_add_le _ _).trans (add_le_add ih (Rigid.unit_norm (s j)).le)
  exact ⟨s,hs,fun j _ => bound j⟩

theorem route_length (v : Lattice) : (hex v:ℝ) ≤ (6/5)*‖pt v‖ := by
  have h := hd_le_norm_ev v
  unfold ev at h
  rw [triPoint_smul,norm_smul,Real.norm_of_nonneg aLJ_pos.le] at h
  have geom : √3 / 2 * hd v ≤ ‖pt v‖ := by
    apply le_of_mul_le_mul_left _ aLJ_pos
    linarith only [h]
  have root : 5/3 ≤ √3 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by positivity)
  rw [show hex v = hd v by unfold hex rad hd; rw [max_assoc]]
  linarith only [geom,mul_le_mul_of_nonneg_right root (Nat.cast_nonneg (α := ℝ) (hd v))]

end Orient.Vib
