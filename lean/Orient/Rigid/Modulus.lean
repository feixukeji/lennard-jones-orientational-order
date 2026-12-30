import Orient.Rigid.Global
import Orient.Rigid.Conformal

open LJ MeasureTheory Set Filter
noncomputable section
namespace Orient.Rigid

theorem modulus : ModulusEstimate := by
  intro D hb ho hc
  rcases D.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · exact ⟨1,one_pos,fun _ _ _ => ⟨E,norm_E,by simp⟩⟩
  let T := fun x : Plane => z + x
  let U := T ⁻¹' D
  have iso : Isometry T := Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
  have cv : Convex ℝ U := by
    intro x hx y hy a b ha h' he
    change z + (a • x + b • y) ∈ D
    have eq : z + (a • x + b • y) = a • (z+x) + b • (z+y) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]
    rw [eq]
    exact hc hx hy ha h' he
  have body : Body U := ⟨iso.antilipschitzWith.isBounded_preimage hb,ho.preimage iso.continuous,
    cv,by simpa [U,T]⟩
  obtain ⟨C,hC,control⟩ := control_unit body
  refine ⟨C,hC,?_⟩
  intro H hp hw
  obtain ⟨F,hf,he⟩ := representative hb ho hp hw
  have mp : MemLp F 2 (volume.restrict D) := by
    have h : MemLp (W ∘ H) 2 (volume.restrict D) :=
      hp.mono (W.continuous.comp_aestronglyMeasurable hp.aestronglyMeasurable)
        (.of_forall fun _ => (W.norm_map _).le)
    exact h.ae_eq he.symm
  have emb : MeasurableEmbedding T := (Homeomorph.addLeft z).measurableEmbedding
  have mt : MeasurePreserving T (volume.restrict U) (volume.restrict D) :=
    (measurePreserving_add_left volume z).restrict_preimage_emb emb D
  have hol : Hol (F ∘ T) U := by
    intro x hx
    exact hf.translate z _ (by rw [LinearIsometryEquiv.symm_apply_apply]; exact hx)
  obtain ⟨c,hc,est⟩ := control _ (mp.comp_measurePreserving mt) hol
  have left := mt.integral_comp emb (fun x => dist (F x) c^2)
  have right := mt.integral_comp emb (errSq F)
  have b : (∫ x in D, dist (F x) c^2) ≤ C * ∫ x in D, errSq F x := by
    rw [← left,← right]
    exact est
  refine ⟨W.symm c, by rw [LinearIsometryEquiv.norm_map,hc], ?_⟩
  have l : (∫ x in D, ‖H x - W.symm c‖^2) = ∫ x in D, dist (F x) c^2 := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,Function.comp_apply,← W.norm_map (H x - W.symm c),map_sub,
      LinearIsometryEquiv.apply_symm_apply, dist_eq_norm]
  have r : (∫ x in D, (‖H x‖-1)^2) = ∫ x in D, errSq F x := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [errSq,hx,Function.comp_apply,LinearIsometryEquiv.norm_map]
  rwa [l,r]

end Orient.Rigid
