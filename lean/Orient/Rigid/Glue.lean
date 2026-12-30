import Orient.Rigid.Energy

/-! Glue estimates on overlapping open pieces. The union need not have
Lipschitz boundary; the overlap cost is an explicit ratio of volumes. -/
open LJ Set MeasureTheory Filter
noncomputable section
namespace Orient.Rigid

def HasEstimate (D : Set Plane) := ∃ C, 0 < C ∧ Estimate D C

variable {U V D : Set Plane}

theorem glue (bu : Bornology.IsBounded U) (bv : Bornology.IsBounded V)
    (ou : IsOpen U) (ov : IsOpen V) (hu : HasEstimate U) (hv : HasEstimate V)
    (hne : (U ∩ V).Nonempty) : HasEstimate (U ∪ V) := by
  obtain ⟨A,hA,ua⟩ := hu
  obtain ⟨B,hB,vb⟩ := hv
  have bi := bu.subset (inter_subset_left (s := U) (t := V))
  have m : 0 < volume.real (U ∩ V) := ENNReal.toReal_pos
    ((ou.inter ov).measure_pos volume hne).ne' bi.measure_lt_top.ne
  have n : 0 ≤ volume.real V := ENNReal.toReal_nonneg
  refine ⟨A + 2*B + 2*(volume.real V * ((2*A + 2*B) / volume.real (U ∩ V))),
    by positivity, ?_⟩
  rintro f ⟨K,hK⟩
  have hu : ∃ K, LipschitzOnWith K f U := ⟨K,hK.mono subset_union_left⟩
  have hv : ∃ K, LipschitzOnWith K f V := ⟨K,hK.mono subset_union_right⟩
  have hi : ∃ K, LipschitzOnWith K f (U ∩ V) :=
    ⟨K,hK.mono (inter_subset_left.trans subset_union_left)⟩
  obtain ⟨a,ha⟩ := ua f hu
  obtain ⟨b,hb⟩ := vb f hv
  let E := ∫ x in U ∪ V, energy f x
  have mono := fun {W} (h : W ⊆ U ∪ V) => energy_mono (bu.union bv) (ou.union ov) ⟨K,hK⟩ h
  have l : (∫ x in U, loss f a x) ≤ A*E :=
    ha.trans (mul_le_mul_of_nonneg_left (mono subset_union_left) hA.le)
  have r : (∫ x in V, loss f b x) ≤ B*E :=
    hb.trans (mul_le_mul_of_nonneg_left (mono subset_union_right) hB.le)
  have hrot : ‖Q a - Q b‖^2 ≤ (2*A + 2*B) / volume.real (U ∩ V) * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ m]
    linarith [compare_on bi (ou.inter ov) hi a b, loss_mono (U := U ∩ V) bu ou hu inter_subset_left a,
      loss_mono (U := U ∩ V) bv ov hv inter_subset_right b]
  have iu := loss_integrable bu ou hu a
  have iv := loss_integrable bv ov hv a
  have hsum := integral_mono_measure (Measure.restrict_union_le U V)
    (Eventually.of_forall (loss_nonneg f a)) (Integrable.add_measure iu iv)
  rw [integral_add_measure iu iv] at hsum
  refine ⟨a, hsum.trans ?_⟩
  change _ ≤ _ * E
  linarith [change_angle bv ov hv a b, mul_le_mul_of_nonneg_left hrot n]

/-! Enlarge a nonempty part until it covers the connected domain. -/
private theorem grow {ι : Type} (s : Finset ι) (W : ι → Set Plane)
    (hb : Bornology.IsBounded D) (hc : IsConnected D)
    (hw : ∀ i, W i ⊆ D ∧ IsOpen (W i) ∧ HasEstimate (W i))
    (hu : U ⊆ D) (ou : IsOpen U) (ne : U.Nonempty) (hu' : HasEstimate U)
    (cover : D ⊆ U ∪ ⋃ i ∈ s, W i) : HasEstimate D := by
  classical
  induction s using Finset.strongInductionOn generalizing U with
  | _ s ih =>
    by_cases hd : D ⊆ U
    · rwa [Subset.antisymm hd hu]
    obtain ⟨x,hx,hnx⟩ := not_subset.mp hd
    have op : IsOpen (⋃ i ∈ s, W i) := isOpen_biUnion fun i _ => (hw i).2.1
    obtain ⟨p,hp'⟩ := ne
    have hp := hu hp'
    have ht : (D ∩ ⋃ i ∈ s, W i).Nonempty := ⟨x,hx,(cover hx).resolve_left hnx⟩
    obtain ⟨y,_,hy,hy'⟩ := hc.2 _ _ ou op cover ⟨p,hp,hp'⟩ ht
    obtain ⟨i,hsi,hyi⟩ := mem_iUnion₂.mp hy'
    have wi := hw i
    have he := glue (hb.subset hu) (hb.subset wi.1) ou wi.2.1 hu' wi.2.2 ⟨y,hy,hyi⟩
    refine ih (s.erase i) (Finset.erase_ssubset hsi) (union_subset hu wi.1) (ou.union wi.2.1)
      ⟨p,Or.inl hp'⟩ he ?_
    intro z hz
    rcases cover hz with h | h
    · exact Or.inl (Or.inl h)
    obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp h
    by_cases eq : j = i
    · subst j; exact Or.inl (Or.inr hzj)
    exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨eq,hj⟩,hzj⟩)

/-- The remaining single-domain analytic inequality. -/
def ConvexEstimate : Prop :=
  ∀ D : Set Plane, Bornology.IsBounded D → IsOpen D → Convex ℝ D → HasEstimate D

theorem finite_cover (h : ConvexEstimate) (hd : FixedShape D) : HasEstimate D := by
  obtain ⟨hb,hc,k,W,he,hw⟩ := hd
  have sub (i) : W i ⊆ D := he.symm ▸ subset_iUnion W i
  have est (i) := h (W i) (hb.subset (sub i)) (hw i).1 (hw i).2
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨i,hi⟩ := mem_iUnion.mp (he ▸ hx : x ∈ ⋃ j, W j)
  refine grow Finset.univ W hb hc (fun i => ⟨sub i,(hw i).1,est i⟩) (sub i) (hw i).1
    ⟨x,hi⟩ (est i) ?_
  simp [he]

end Orient.Rigid
