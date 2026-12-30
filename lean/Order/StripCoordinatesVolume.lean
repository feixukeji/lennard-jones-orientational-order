import Orient.Swap.Str.White
import Order.IdealGibbs

noncomputable section
open LJ LJ.Local MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str.StripCoordinates

variable {I J K L : Type}

-- Read a single family in the order prescribed by two sets of output labels.
private def splitPi (e : K ⊕ L ≃ I) :
    (I → Plane) ≃ᵐ ((K → Plane) × (L → Plane)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : I => Plane) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : K ⊕ L => Plane))

private lemma splitPi_apply (e : K ⊕ L ≃ I) (x : I → Plane) :
    splitPi e x = (fun k => x (e (.inl k)),fun l => x (e (.inr l))) := by
  have read (i : K ⊕ L) := Equiv.piCongrLeft_symm_apply (fun _ : I => Plane) e x i
  exact Prod.ext (funext fun k => read (.inl k)) (funext fun l => read (.inr l))

def permute (e : K ⊕ L ≃ I ⊕ J) :
    ((I → Plane) × (J → Plane)) ≃ᵐ ((K → Plane) × (L → Plane)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => Plane)).symm.trans (splitPi e)

lemma permute_apply (e : K ⊕ L ≃ I ⊕ J) (x : I → Plane) (y : J → Plane) :
    permute e (x,y) =
      (fun k => Sum.elim x y (e (.inl k)),fun l => Sum.elim x y (e (.inr l))) := by
  have join : (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => Plane)).symm (x,y) =
      Sum.elim x y := by funext i; cases i <;> rfl
  rw [permute,MeasurableEquiv.coe_trans,Function.comp_apply,join,splitPi_apply]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private lemma splitPi_volume (e : K ⊕ L ≃ I) :
    MeasurePreserving (splitPi e) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : K ⊕ L => Plane)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : I => Plane) e).symm

-- Keeping 0 ≤ H in the characterization also covers empty families.
private lemma in_balls (z : (I → Plane) × (J → Plane)) (H : ℝ) :
    z ∈ (Metric.closedBall 0 H ×ˢ Metric.closedBall 0 H :
      Set ((I → Plane) × (J → Plane))) ↔
        0 ≤ H ∧ ∀ i, ‖Sum.elim z.1 z.2 i‖ ≤ H := by
  simp only [Set.mem_prod,Metric.mem_closedBall,dist_zero_right]
  constructor
  · rintro ⟨hx,hy⟩
    have h := (norm_nonneg _).trans hx
    refine ⟨h,?_⟩
    rintro (i|j)
    · exact (pi_norm_le_iff_of_nonneg h).mp hx i
    exact (pi_norm_le_iff_of_nonneg h).mp hy j
  rintro ⟨h,m⟩
  exact ⟨(pi_norm_le_iff_of_nonneg h).mpr fun i => m (.inl i),
    (pi_norm_le_iff_of_nonneg h).mpr fun j => m (.inr j)⟩

lemma permute_volume (e : K ⊕ L ≃ I ⊕ J) (H : ℝ) :
    MeasurePreserving (permute e)
      ((volume.restrict (Metric.closedBall 0 H)).prod (volume.restrict (Metric.closedBall 0 H)))
      ((volume.restrict (Metric.closedBall 0 H)).prod (volume.restrict (Metric.closedBall 0 H))) := by
  have mp : MeasurePreserving (permute e) volume volume :=
    (splitPi_volume e).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => Plane))
  have pre : permute e ⁻¹' (Metric.closedBall 0 H ×ˢ Metric.closedBall 0 H) =
      Metric.closedBall 0 H ×ˢ Metric.closedBall 0 H := by
    apply Set.ext
    rintro ⟨x,y⟩
    rw [Set.mem_preimage,in_balls,in_balls,permute_apply]
    refine and_congr Iff.rfl (e.forall_congr ?_)
    rintro (k|l) <;> rfl
  rw [Measure.prod_restrict,Measure.prod_restrict,← pre]
  exact mp.restrict_preimage_emb (permute e).measurableEmbedding _

variable {S V : Finset Lattice}

private def splitLabels (sub : S ⊆ V) : ↥S ⊕ ↥(V \ S : Finset Lattice) ≃ ↥V where
  toFun := Sum.elim (fun i => ⟨i.val,sub i.property⟩)
    (fun i => ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩)
  invFun i := if h : i.val ∈ S then .inl ⟨i.val,h⟩
    else .inr ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,h⟩⟩
  left_inv := by
    rintro (i|i)
    · simp [i.property]
    simp [(Finset.mem_sdiff.mp i.property).2]
  right_inv := by
    intro i
    by_cases h : i.val ∈ S <;> simp [h]

lemma block_coordinates {d : ℕ} {c : ℝ} (sub : S ⊆ V) (T : (S → Plane) ≃L[ℝ] Vec d)
    (vol : (volume : Measure (S → Plane)).map T = ENNReal.ofReal c • volume) :
    ∃ E : (V → Plane) ≃ᵐ (Vec d × ((V \ S : Finset Lattice) → Plane)),
      (∀ X, E X = (T (restrict S (extendByZero V X)),restrict (V \ S) (extendByZero V X))) ∧
      (volume : Measure (V → Plane)).map E = ENNReal.ofReal c • (volume.prod volume) := by
  let e := splitLabels sub
  let U := T.toHomeomorph.toMeasurableEquiv.prodCongr
    (MeasurableEquiv.refl ((V \ S : Finset Lattice) → Plane))
  refine ⟨(splitPi e).trans U,?_,?_⟩
  · intro X
    have read : splitPi e X =
        (restrict S (extendByZero V X),restrict (V \ S) (extendByZero V X)) := by
      rw [splitPi_apply]
      apply Prod.ext <;> funext i
      · simp [e,splitLabels,restrict,extendByZero,sub i.property]
      simp [e,splitLabels,restrict,extendByZero,(Finset.mem_sdiff.mp i.property).1]
    rw [MeasurableEquiv.coe_trans,Function.comp_apply,read]
    rfl
  rw [MeasurableEquiv.coe_trans,← Measure.map_map U.measurable (splitPi e).measurable,
    (splitPi_volume e).map_eq,Measure.volume_eq_prod]
  change Measure.map (Prod.map T id)
    ((volume : Measure (S → Plane)).prod (volume : Measure ((V \ S : Finset Lattice) → Plane))) = _
  rw [← Measure.map_prod_map _ _ T.continuous.measurable measurable_id,Measure.map_id,vol,
    Measure.prod_smul_left]

end Orient.Swap.Str.StripCoordinates
