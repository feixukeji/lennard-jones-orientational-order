import Orient.Rigid.Glue
import Orient.Rigid.Similarity

open Set LJ LJ.Local
namespace Orient.Rigid

theorem of_convex (h : ConvexEstimate) : Rigidity := by
  intro D hd
  obtain ⟨C,hC,est⟩ := finite_cover h hd
  obtain ⟨_,_,k,W,rfl,hw⟩ := hd
  refine ⟨C,hC,fun a r θ hr => ?_⟩
  exact similar (isOpen_iUnion fun i => (hw i).1).measurableSet est a hr θ

theorem rigidity_iff_convex : Rigidity ↔ ConvexEstimate := by
  refine ⟨?_, of_convex⟩
  intro h D hd ho hc
  rcases D.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1,one_pos,fun _ _ => ⟨0,by simp⟩⟩
  have hs : FixedShape D :=
    ⟨hd,hc.isConnected ne,1,fun _ => D,
      Subset.antisymm (subset_iUnion (fun _ : Fin 1 => D) 0) (iUnion_subset fun _ => Subset.rfl),
      fun _ => ⟨ho,hc⟩⟩
  obtain ⟨C,hC,est⟩ := h D hs
  have eq : dilation 0 1 0 D = D := by
    have h₀ (x : Plane) : rotP 0 x = x := by
      ext i; fin_cases i <;> simp [rotP_apply0,rotP_apply1]
    simp [dilation,h₀]
  have e : Estimate (dilation 0 1 0 D) C := est 0 1 0 one_pos
  exact ⟨C,hC,eq ▸ e⟩

end Orient.Rigid
