import Order.FrameWindow

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma turn_column (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (a : G.Angles) (s : G.Sites) (j : Fin 6) :
    G.smoothColumn a (adjust G.ext.layout j s) =
      (symmetry j false).Q (G.smoothColumn a s) := by
  have width : G.width (adjust G.ext.layout j s) = G.width s := rfl
  by_cases one : G.width s = 1
  · rw [G.smooth_one a _ (width.trans one),G.smooth_one a s one,direction_add]
  have big : 2 ≤ G.width s := by have := G.width_pos s; omega
  unfold smoothColumn
  rw [width]
  unfold blend
  rw [map_smul,map_sum]
  apply congrArg (fun z : Plane => (∑ v ∈ ball (G.width s), weight (G.width s) v)⁻¹ • z)
  refine Finset.sum_equiv (symmetry j false).σ ?_ ?_
  · intro v
    rw [symmetry_index,Rec.Fibre.turn_mem]
  intro v hv
  have room : hex v ≤ 12*G.width s := by have := Rec.Fibre.in_ball.mp hv; omega
  rw [symmetry_index,map_smul,columns,G.change_axis hl hq tc fixed s big j v room,direction_add]
  simp only [columns,weight,Rec.Fibre.turn_hex]

theorem smooth_direction (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (a : G.Angles) (s : G.Sites) (pos : 0 < ‖G.smoothColumn a s‖) :
    Fans.direction (G.smoothAngle a) s = FrameAverage.unit (G.smoothColumn a s) := by
  rcases s with ⟨i,k⟩
  have adj : adjust G.ext.layout k (i,0) = (i,k) := by
    change (i,(0:Fin 6)+k) = _
    rw [zero_add]
  rw [← adj,G.turn_column hl hq tc fixed,LinearIsometryEquiv.norm_map] at pos
  have base : Fans.direction (G.smoothAngle a) (i,0) =
      FrameAverage.unit (G.smoothColumn a (i,0)) := by
    apply (rotP (G.smoothAngle a i)).injective
    change rotP (G.smoothAngle a i) ((rotP (G.smoothAngle a i)).symm (pt (eu 0))) = _
    rw [LinearIsometryEquiv.apply_symm_apply,show pt (eu 0) = Rigid.E from Rigid.unit_eq 0]
    exact (principal_spec (x := FrameAverage.unit (G.smoothColumn a (i,0)))
      (norm_smul_inv_norm (norm_pos_iff.mp pos)) Rigid.norm_E).1.symm
  rw [← adj,direction_add,G.turn_column hl hq tc fixed,base]
  simp only [FrameAverage.unit,map_smul,LinearIsometryEquiv.norm_map]

end Orient.Vib.Pinned.Net
