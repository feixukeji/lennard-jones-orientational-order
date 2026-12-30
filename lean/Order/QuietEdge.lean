import Orient.Rec.Fibre.Gradient
import Orient.Vib.Gra.Bulk

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Fibre

theorem quiet_edge {b D : ℝ} {n : ℕ} {X Y : Patch} {v : Lattice}
    (aff : Vib.AffinePatch Y) (hb : 0 ≤ b)
    (q : ∀ k ≤ n, Quiet b k (fun z => X (v+z)))
    (neighbors : ∀ a, Quiet b 0 (fun z => X (v+eu a+z)))
    (close : ∀ u ∈ ball (2*2^n), ‖X (v+u) - Y (v+u)‖ ≤ D) (a : Fin 6) :
    ‖(X-Y) v-(X-Y) (v+eu a)‖ ≤ 10*b+2*D/2^n := by
  let P (Z : Patch) : Patch := (fun z => Z (v+z)) ∘ turn a false
  have ax : Accurate b n (P X) := by
    refine ⟨fun k hk => quiet_turn (q k hk) a, ?_⟩
    have shift : (fun z => P X ((0,1)+z)) =
        (fun z => X (v+eu (a+1)+z)) ∘ turn a false := by
      funext z
      change X (v+turn a false (eu 1+z)) = X (v+eu (a+1)+turn a false z)
      rw [turn_add, turn_eu, add_assoc]
    rw [shift]
    exact quiet_turn (neighbors (a+1)) a
  have translate {Z : Patch} (h : Vib.AffinePatch Z) (w : Lattice) :
      Vib.AffinePatch (fun z => Z (w+z)) := by
    intro i j
    dsimp only
    rw [← add_assoc, h (w+i) j, add_zero, h w j, add_sub_cancel_left]
  have quiet {Z : Patch} (h : Vib.AffinePatch Z) (k : ℕ) : Quiet b k Z := by
    intro f hf
    rw [h.vanish hf]
    simpa [frob] using hb
  have affine : Vib.AffinePatch (P Y) := (translate aff v).turn_patch a false
  have ay : Accurate b n (P Y) :=
    ⟨fun k _ => quiet affine k, quiet (translate affine (0,1)) 0⟩
  have est := edge_diff ax ay hb (D := D) fun u hu => close _ ((turn_mem a false).mpr hu)
  have first : turn a false (1,0) = eu a := by
    rw [show ((1,0) : Lattice) = eu 0 from rfl, turn_eu, add_zero]
  rw [norm_sub_rev, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
  simpa only [P, Function.comp_apply, first, turn_zero, add_zero] using est

end Orient.Rec
