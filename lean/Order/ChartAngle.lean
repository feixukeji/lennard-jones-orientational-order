import Order.TurnSymmetry

noncomputable section
open LJ LJ.Local Real
namespace Orient.Vib.Pinned

theorem spin_angle (k : Fin 6) :
    ∃ t : ℝ, ∀ x, rotP t x = (symmetry k false).Q.symm x := by
  let Q := (symmetry k false).Q
  obtain ⟨t, ht⟩ := Rigid.turn_to Rigid.E (Q.symm Rigid.E)
  have along : rotP t Rigid.E = Q.symm Rigid.E := by
    rw [Q.symm.norm_map, sub_self, abs_zero] at ht
    exact dist_eq_zero.mp ht
  have normal : rotP t (rotJ Rigid.E) = Q.symm (rotJ Rigid.E) := by
    rw [normal_turn, along]
    apply Q.injective
    simp [Q, symmetry_normal, signed]
  refine ⟨t, fun x => congrFun (ext_direction (A := rotP t) (B := Q.symm)
    Rigid.norm_E along normal ?_ ?_) x⟩
  all_goals intros; simp only [map_add, map_smul]

end Orient.Vib.Pinned
