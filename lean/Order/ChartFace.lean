import Order.WallChart

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma chart_face (phys : Bool) (u : b.Space) {s : G.Sites} (h : G.chartAt s 8)
    (j : Fin 6) (rev : Bool) :
    let Y := G.diff phys u s ∘ turn j rev
    let A := Y (1,0) - Y 0
    let B := Y (0,1) - Y 0
    let C := Y (-1,1) - Y 0
    ‖Mod.four (Concrete.columns A B - Concrete.columns (B-C) B)‖^2 ≤ 64*G.gradient phys u := by
  intro Y A B C
  have spoke (k : Fin 6) (v : Lattice) (hv : hex v ≤ 1) :
      ‖Vib.edge (G.diff phys u s) (eu k) v‖^2 ≤ 2*G.gradient phys u := by
    have len : hex (eu k) = 1 := Rigid.hex_one.mpr ⟨k, rfl⟩
    have inside : hex (v+eu k) ≤ 8 := (Rec.Fibre.hex_add _ _).trans (by omega)
    rw [G.chart_step phys h (hv.trans (by decide)) k inside u, ← G.stride_energy phys u k]
    exact single_le_sum (f := fun i : G.Sites =>
      ‖G.components phys u (stride G.frame k i) - G.components phys u i‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (move G.frame v s))
  have ha : ‖A‖^2 ≤ 2*G.gradient phys u := by
    simpa [A, Y, turn, Vib.edge] using spoke j 0 (by decide)
  have hb : ‖B‖^2 ≤ 2*G.gradient phys u := by
    simpa [B, Y, turn, Vib.edge] using spoke (if rev then j-1 else j+1) 0 (by decide)
  have eq : B-C = Vib.edge (G.diff phys u s) (eu j) (turn j rev (-1,1)) := by
    rw [show B-C = Y (0,1) - Y (-1,1) from sub_sub_sub_cancel_right _ _ _]
    simp [Y, Vib.edge, turn, add_comm]
  have hc : ‖B-C‖^2 ≤ 2*G.gradient phys u := by
    rw [eq]
    exact spoke j _ (by rw [Rec.Fibre.turn_hex]; decide)
  rw [map_sub]
  exact (Mod.sub_sq _ _).trans (by
    linarith only [ha, hb, hc, Mod.columns_sq A B, Mod.columns_sq (B-C) B])

end Orient.Vib.Pinned.Net
