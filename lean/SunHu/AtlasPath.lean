import SunHu.Atlas
open LJ LJ.Local Real
open scoped Classical
noncomputable section
namespace SunHu.Rigid.Atlas
variable {ι : Type*} {l : ℝ} (g : Atlas ι l)

theorem next_close (i : State ι) (k j : Fin 6) :
    ‖g.edge (g.step k i) j - turn j (g.edge i 0)‖ ≤ 0.03*l := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (turn j (g.edge (g.step k i) 0)) _).trans
  rw [←turn_sub,turn_norm]
  linarith [g.approx (g.step k i) j,g.transport i k]

theorem face (i : State ι) (k : Fin 6) :
    g.edge (g.step k i) (k+2) = g.edge i (k+1)-g.edge i k ∧
      g.step (k+2) (g.step k i) = g.step (k+1) i := by
  let u := g.edge i (k+1)-g.edge i k
  let v := g.edge (g.step k i) (k+2)
  let w := turn (k+2) (g.edge i 0)
  have near : ‖u-w‖ ≤ 0.02*l := by
    unfold u w
    rw [turn_two,sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    linarith [g.approx i (k+1),g.approx i k]
  have eq : ‖v-u‖ ≤ 0.05*l := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
    rw [norm_sub_rev w u]
    linarith [show ‖v-w‖ ≤ 0.03*l from g.next_close i k _]
  have a : g.edge i (k+1) ≠ g.edge i k := (g.unique i).ne (by omega)
  have s : ‖u‖ ≤ 1.3*l := by
    have z := norm_le_norm_sub_add u v
    rw [norm_sub_rev u v] at z
    have t : ‖v‖ ≤ 1.02*l := (g.size _ _).2
    linarith [g.pos]
  obtain ⟨m,h⟩ := g.tri _ _ (g.belongs i k) _ (g.belongs i (k+1)) a s
  have vw : v = u := by
    rw [←g.step_base] at m
    exact (g.r _).sep _ (g.belongs (g.step k i) (k+2)) _ m (by
      exact eq.trans_lt (by linarith [g.pos]))
  refine ⟨vw,g.near_state ?_ ?_⟩
  · rw [step_base,show g.edge (g.step k i) (k+2) = u from vw,g.step_base,
      g.step_base]
    exact h
  · apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (g.edge (g.step k i) 0) _) _
    have t := norm_sub_le_norm_sub_add_norm_sub (g.edge (g.step k i) 0) (g.edge i 0)
      (g.edge (g.step (k+1) i) 0)
    rw [norm_sub_rev (g.edge i 0)] at t
    linarith [g.transport (g.step k i) (k+2),g.transport i k,g.transport i (k+1),g.pos]

theorem path (i : State ι) :
    g.step 0 (g.step 1 i) = g.step 1 (g.step 0 i) ∧
    g.edge i 0 + g.edge (g.step 0 i) 1 = g.edge i 1 + g.edge (g.step 1 i) 0 := by
  have a : g.step 2 (g.step 0 i) = g.step 1 i := (g.face i 0).2
  have b : g.step 5 (g.step 1 i) = g.step 0 i := by
    rw [←a]
    exact g.step_back 2 _
  have e := g.face (g.step 1 i) 5
  rw [b,show (5:Fin 6)+2 = 1 by decide,show (5:Fin 6)+1 = 0 by decide] at e
  have z := g.step_edge 2 (g.step 0 i)
  rw [a,show (2:Fin 6)+3 = 5 by decide] at z
  have c : g.edge (g.step 0 i) 2 = g.edge i 1 - g.edge i 0 := (g.face i 0).1
  rw [c] at z
  rw [z] at e
  exact ⟨e.2.symm,by rw [e.1]; abel⟩

end SunHu.Rigid.Atlas

