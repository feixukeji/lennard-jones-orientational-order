import Order.DepthScale

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

theorem width_gap (hl : 0 < l) (pin : b.K.Nonempty) (s : G.Sites) (v : Lattice) :
    |(G.width (move G.frame v s):ℝ)-G.width s| < 1 + (hex v:ℝ)/512 := by
  obtain ⟨z, hz⟩ := pin
  let : Nonempty ↥b.K := ⟨⟨z, hz⟩⟩
  have depth_le (x y : Plane) :
      depth p b.K l x ≤ depth p b.K l y + sepDist p x y / l := by
    unfold depth
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hl.le
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun i => sub_le_iff_le_add.mpr ?_
    rw [add_comm]
    exact (ciInf_le (Finite.bddBelow_range _) i).trans (p.sep_triangle x y i.val)
  let X (i : G.Sites) := G.ext.layout.lift i.1
  have rounded (i : G.Sites) :
      depth p b.K l (X i) / 1024 < (G.width i : ℝ) ∧
      (G.width i : ℝ) ≤ depth p b.K l (X i) / 1024 + 1 := by
    have nn : 0 ≤ depth p b.K l (X i) :=
      div_nonneg (Real.iInf_nonneg (fun _ => p.sep_nonneg _ _)) hl.le
    unfold width level scale
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨Nat.lt_floor_add_one _, add_le_add
      (Nat.floor_le (by positivity : 0 ≤ depth p b.K l (X i) / 1024)) le_rfl⟩
  have gap (i j : G.Sites) (h : sepDist p (X i) (X j) ≤ 2*hex v*l) :
      (G.width i : ℝ) - G.width j < 1 + (hex v : ℝ)/512 := by
    have dist : sepDist p (X i) (X j) / l ≤ 2*hex v := (div_le_iff₀ hl).mpr h
    linarith only [(rounded i).2, (rounded j).1, depth_le (X i) (X j), dist]
  have travel := move_dist G.frame hl s v
  exact abs_sub_lt_iff.mpr ⟨gap _ _ ((p.sep_symm _ _).trans_le travel), gap _ _ travel⟩

theorem width_step (hl : 0 < l) (pin : b.K.Nonempty) (s : G.Sites) (k : Fin 6) :
    |(G.width (stride G.frame k s):ℝ)-G.width s| ≤ 1 := by
  have len : hex (eu k) = 1 := Rigid.hex_one.mpr ⟨k, rfl⟩
  have single : move G.frame (eu k) = stride G.frame k := by
    have dir : pathDir (eu k) 0 = k := by
      apply Rec.Fibre.eu_inj
      simpa only [len, pointAt, sum_range_one] using finish (eu k)
    rw [move, len, steps, dir]
    rfl
  have gap := G.width_gap hl pin s (eu k)
  rw [single, len, Nat.cast_one] at gap
  have lt : |(G.width (stride G.frame k s) : ℤ) - G.width s| < 2 := by
    exact_mod_cast gap.trans (by norm_num : (1:ℝ) + 1/512 < 2)
  exact_mod_cast (show |(G.width (stride G.frame k s) : ℤ) - G.width s| ≤ 1 by omega)

theorem width_compare (hl : 0 < l) (pin : b.K.Nonempty) (s : G.Sites) {v : Lattice}
    (mem : v ∈ ball (12*G.width s)) :
    G.width (move G.frame v s) ≤ 3*G.width s ∧ G.width s ≤ 3*G.width (move G.frame v s) := by
  have radius : (hex v : ℝ) ≤ 12*G.width s := by exact_mod_cast (mem_filter.mp mem).2
  have pos (i : G.Sites) : (1:ℝ) ≤ G.width i := by exact_mod_cast G.width_pos i
  obtain ⟨up, down⟩ := abs_sub_lt_iff.mp (G.width_gap hl pin s v)
  constructor
  · exact_mod_cast (show (G.width (move G.frame v s) : ℝ) ≤ 3*G.width s by
      linarith only [up, radius, pos s])
  · exact_mod_cast (show (G.width s : ℝ) ≤ 3*G.width (move G.frame v s) by
      linarith only [down, radius, pos (move G.frame v s)])

end Orient.Vib.Pinned.Net
