import SunHu.Cell
import SunHu.Poisson

/-! Split a continuum grand-canonical sector on a disjoint union of
bounded Borel domains. No reference to an enumeration of configurations. -/
open MeasureTheory LJ LJ.Local Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Unordered

def join (ξ : Config) (s : Finset Plane) : Config :=
  ⟨(s:Set Plane) ∪ ξ.1,fun r => by
    rw [Set.union_inter_distrib_right]
    exact (s.finite_toSet.subset Set.inter_subset_left).union (ξ.2 r)⟩

theorem join_atoms (ξ : Config) {k : ℕ} (x : Fin k → Plane) :
    join ξ (atoms x) = ξ.add x := by
  apply Config.ext'
  simp [join,atoms,Config.add,Finset.coe_image]

theorem join_pair (ξ : Config) {k j : ℕ} (x : Fin k → Plane) (y : Fin j → Plane) :
    join ξ (atoms x ∪ atoms y) = (ξ.add x).add y := by
  apply Config.ext'
  simp [join,atoms,Config.add,Finset.coe_image,Set.union_comm,
    Set.union_left_comm]

def allIn (s : Finset Plane) (D : Set Plane) := ∀ z ∈ s, z ∈ D

def parts (U V : Set Plane) (ξ : Config) (f : Config → ℝ≥0∞) (s t : Finset Plane) :=
  if allIn s U ∧ allIn t V then f (join ξ (s ∪ t)) else 0

variable {U V D : Set Plane} {f : Config → ℝ≥0∞}

theorem tags {k : ℕ} {U : Set Plane} (m : MeasurableSet U) (s : Finset (Fin k)) :
    MeasurableSet {x : Fin k → Plane | allIn (s.image x) U} := by
  have h : {x : Fin k → Plane | allIn (s.image x) U} = ⋂ i ∈ s, {x | x i ∈ U} := by
    ext x
    simp [allIn]
  rw [h]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => measurable_pi_apply i m))

theorem measurable_parts (hu : MeasurableSet U) (hv : MeasurableSet V) (ξ : Config)
    (m : Measurable f) (k : ℕ) (s : Finset (Fin k)) :
    Measurable (fun x : Fin k → Plane => parts U V ξ f (s.image x) ((univ \ s).image x)) := by
  have e (x : Fin k → Plane) : s.image x ∪ (univ \ s).image x = atoms x := by
    rw [←image_union,union_sdiff_of_subset (subset_univ _)]
    rfl
  simp only [parts,e,join_atoms]
  exact Measurable.ite ((tags hu s).inter (tags hv (univ \ s)))
    (m.comp (Spec.add_section ξ k)) measurable_const

theorem unique_split (cover : D = U ∪ V) (disj : Disjoint U V)
    (ξ : Config) (f : Config → ℝ≥0∞) (X : Finset Plane) (h : allIn X D) :
    (∑ s ∈ X.powerset, parts U V ξ f s (X \ s)) = f (join ξ X) := by
  let A := X.filter (· ∈ U)
  have e : A ⊆ X := filter_subset _ _
  have p : allIn A U ∧ allIn (X \ A) V := by
    refine ⟨fun _ b => (mem_filter.mp b).2,?_⟩
    intro x b
    obtain ⟨a,u⟩ := mem_sdiff.mp b
    rw [cover] at h
    exact (h x a).resolve_left (fun l => u (mem_filter.mpr ⟨a,l⟩))
  rw [sum_eq_single_of_mem A (mem_powerset.mpr e)]
  · rw [parts,ite_eq_left p,union_sdiff_of_subset e]
  · intro s hs ne
    apply ite_eq_right
    rintro ⟨a,b⟩
    apply ne
    ext x
    exact ⟨fun hx => mem_filter.mpr ⟨mem_powerset.mp hs hx,a x hx⟩,
      fun l => by
        obtain ⟨h₁,h₂⟩ := mem_filter.mp l
        by_contra k
        exact Set.disjoint_left.mp disj h₂ (b x (mem_sdiff.mpr ⟨h₁,k⟩))⟩

def region (U : Set Plane) (n : ℕ) := Set.univ.pi (fun _ : Fin n => U)
theorem region_meas (hu : MeasurableSet U) (n) : MeasurableSet (region U n) :=
  MeasurableSet.univ_pi fun _ => hu

theorem region_eq (U : Set Plane) (n : ℕ) :
    tuples (volume.restrict U) (Fin n) = volume.restrict (region U n) := by
  rw [tuples,region,volume_pi,Measure.restrict_pi_pi]

theorem inside_iff {k : ℕ} {x : Fin k → Plane} :
    allIn (atoms x) U ↔ x ∈ region U k := by
  simp [atoms,allIn,region,Set.mem_pi]




theorem double_meas (ξ : Config) (k l : ℕ) (m : Measurable f) :
    Measurable (fun z : (Fin k → Plane) × (Fin l → Plane) => f ((ξ.add z.1).add z.2)) :=
  m.comp ((Spec.add_meas l).comp
    (((Spec.add_section ξ k).comp measurable_fst).prodMk measurable_snd))

theorem split_sector (hu : MeasurableSet U) (hv : MeasurableSet V)
    (cover : D = U ∪ V) (ξ : Config) (m : Measurable f) (k l : ℕ) :
    pair (volume.restrict D) (parts U V ξ f) (Fin k) (Fin l) =
    ∫⁻ x in region U k, ∫⁻ y in region V l, f ((ξ.add x).add y) := by
  let F := fun z : (Fin k → Plane) × (Fin l → Plane) => f ((ξ.add z.1).add z.2)
  let A := region U k ×ˢ region V l
  have ma : MeasurableSet A := (region_meas hu k).prod (region_meas hv l)
  have inc : A ⊆ region D k ×ˢ region D l := by
    rintro ⟨x,y⟩ ⟨a,b⟩
    rw [cover]
    exact ⟨fun i m => Or.inl (a i m),fun j m => Or.inr (b j m)⟩
  have e : (fun z : (Fin k → Plane) × (Fin l → Plane) =>
      parts U V ξ f (atoms z.1) (atoms z.2)) = A.indicator F := by
    funext z
    simp only [parts,inside_iff,join_pair,Set.indicator,F,A,Set.mem_prod]
  rw [pair,e,region_eq,region_eq,lintegral_indicator ma,
    Measure.prod_restrict,Measure.restrict_restrict_of_subset inc]
  unfold A
  rw [←Measure.prod_restrict,lintegral_prod F (double_meas ξ k l m).aemeasurable]

def base (D : Set Plane) (ξ : Config) (f : Config → ℝ≥0∞) :=
  ∑' k : ℕ, (k.factorial:ℝ≥0∞)⁻¹ * ∫⁻ x in region D k, f (ξ.add x)

theorem split_base (hu : MeasurableSet U) (hv : MeasurableSet V)
    (cover : D = U ∪ V) (disj : Disjoint U V) (ξ : Config) (m : Measurable f) :
    base D ξ f = base U ξ (fun X => base V X f) := by
  have left : base D ξ f = integral (volume.restrict D)
      (fun X => ∑ s ∈ X.powerset, parts U V ξ f s (X \ s)) := by
    apply tsum_congr
    intro k
    rw [region_eq]
    congr 1
    apply setLIntegral_congr_fun (region_meas (cover.symm ▸ hu.union hv) k)
    intro x hx
    dsimp only
    rw [unique_split cover disj ξ f _ (inside_iff.mpr hx),join_atoms]
  refine (left.trans (split (volume.restrict D) (parts U V ξ f) (measurable_parts hu hv ξ m))).trans ?_
  unfold pairIntegral
  apply tsum_congr
  intro k
  unfold base
  have h (l : ℕ) : Measurable fun x : Fin k → Plane =>
      (l.factorial:ℝ≥0∞)⁻¹ * ∫⁻ y in region V l, f ((ξ.add x).add y) :=
    measurable_const.mul ((double_meas ξ k l m).lintegral_prod_right')
  rw [lintegral_tsum (fun l => (h l).aemeasurable), ←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  rw [split_sector hu hv cover ξ m,lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (by positivity)),mul_assoc]

end SunHu.Unordered

