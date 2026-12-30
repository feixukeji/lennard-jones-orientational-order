import Orient.Vib.Gra.Coefficient
import Orient.Rec.Fibre.FaceError

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib
open Concrete
open scoped Fin.CommRing

theorem spoke_symmetry (a : Fin 6) (b : Bool) :
    ∃ s : LatticeSymmetry, (∀ v, s.σ v = turn a b v) ∧
      ∀ i, s.Q (pt (eu i)) = pt (eu (if b then a-i else a+i)) := by
  have rot (v : Lattice) : LatticeSymmetry.rotation.σ v = turn 1 false v := by
    change R v = _
    rw [turn, ite_eq_right (by decide), show eu 1 = (0,1) by decide,
      show eu ((1 : Fin 6) + 1) = (-1,1) by decide]
    ext <;> simp [R]
  have turns (n : ℕ) : ∃ s : LatticeSymmetry, ∀ v, s.σ v = turn (n : Fin 6) b v := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      cases b
      · exact ⟨⟨Equiv.refl _, LinearIsometryEquiv.refl _ _, rfl, fun _ => rfl⟩,
          fun v => (Rec.Fibre.turn_id v).symm⟩
      · refine ⟨LatticeSymmetry.reflection, fun v => ?_⟩
        change LatticeSymmetry.reflectIndex v = _
        rw [turn, ite_eq_left rfl, show eu 0 = (1,0) by decide,
          show eu ((0 : Fin 6) - 1) = (1,-1) by decide]
        ext <;> simp [LatticeSymmetry.reflectIndex]
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      let r := LatticeSymmetry.rotation
      refine ⟨⟨s.σ.trans r.σ, s.Q.trans r.Q, ?_, ?_⟩, ?_⟩
      · exact (congrArg r.σ s.zero).trans r.zero
      · intro v
        exact (r.comm (s.σ v)).trans (congrArg r.Q (s.comm v))
      · intro v
        change LatticeSymmetry.rotation.σ (s.σ v) = _
        rw [rot, hs, Rec.Fibre.turn_turn, Nat.cast_succ, add_comm]
  obtain ⟨s, hs⟩ := turns a.val
  rw [Fin.cast_val_eq_self] at hs
  refine ⟨s, hs, fun i => ?_⟩
  rw [← s.comm, hs, Rec.Fibre.Mesh.eu_turn]

end Orient.Vib
