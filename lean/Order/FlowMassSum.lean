import Order.FlowMassDefs

/-! The larger index set is a common set of channels for all subclouds.
Keep the identity in ENNReal until finiteness has been established. -/
noncomputable section
open LJ Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Flow.Mass
open Swap.Jet

variable {r : Run} {j : ℕ} {p : Period} {t : ℝ} {z : Plane} {X Y : Cloud} {i : Index}
  {l : Swap.Word}

lemma fits_mono (sub : Y ⊆ X) (h : fits r j Y i) : fits r j X i := by
  refine ⟨h.1.trans sub,h.2.1,fun v hv => ?_,h.2.2.2⟩
  obtain ⟨x,hx,e⟩ := h.2.2.1 v hv
  obtain ⟨hy,out⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x,Finset.mem_sdiff.mpr ⟨sub hy,out⟩,e⟩

lemma indices_mono (sub : Y ⊆ X) : indices r j Y ⊆ indices r j X :=
  fun _ hi => mem_indices.mpr (fits_mono sub (mem_indices.mp hi))

lemma sum_indices (r : Run) (j : ℕ) (X : Cloud) (F : Index → ℝ≥0∞) :
    ∑ i ∈ indices r j X, F i =
      ∑ D ∈ X.powerset, ∑' f : r.labels j (X \ D), F (D,f.val) := by
  unfold indices
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun D _ => ?_
    have : Finite (r.labels j (X \ D)) := labels_finite ..
    let : Fintype (r.labels j (X \ D)) := Fintype.ofFinite _
    rw [Finset.sum_image (fun _ _ _ _ e => congrArg Prod.snd e),tsum_fintype]
    exact Finset.sum_subtype _ (p := fun f => f ∈ r.labels j (X \ D))
      (fun f => Set.Finite.mem_toFinset _) (fun f => F (D,f))
  intro D _ E _ ne
  refine Finset.disjoint_left.mpr fun b hd he => ?_
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨g,_,eq⟩ := Finset.mem_image.mp he
  exact ne (congrArg Prod.fst eq.symm)

lemma charge_nonneg (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane)
    (X : Cloud) (i : Index) (l : Swap.Word) (A : Cloud) : 0 ≤ charge r j p t z X i l A := by
  unfold charge
  split
  · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  exact le_rfl

def amount (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane)
    (Y : Cloud) (i : Index) (l : Swap.Word) :=
  integrate (r.a.topBit j+1) p.domain fun A => ENNReal.ofReal (charge r j p t z Y i l A)

lemma amount_off (h : ¬ fits r j Y i) : amount r j p t z Y i l = 0 := by
  simp [amount,charge,h,integrate]

lemma amount_sum (sub : Y ⊆ X) :
    ∑ i ∈ indices r j X, amount r j p t z Y i l = r.incoming j p z t Y l (r.flow j t) := by
  rw [← Finset.sum_subset (indices_mono sub) (fun i _ hi => amount_off (mt mem_indices.mpr hi)),
    sum_indices]
  unfold Run.incoming
  refine Finset.sum_congr rfl fun D hd => tsum_congr fun f => ?_
  have fit : fits r j Y (D,f.val) := ⟨Finset.mem_powerset.mp hd,f.property⟩
  simp only [amount,charge,fit,↓reduceIte,ActionMeasure.energy]

lemma sum_real (sub : Y ⊆ X)
    (m : ∀ i, Measurable fun x : Sample (r.a.topBit j+1) => charge r j p t z Y i l (cloud x))
    (fin : r.incoming j p z t Y l (r.flow j t) ≠ ⊤) :
    let μ := reference (r.a.topBit j+1) p.domain
    let F := fun i (x : Sample (r.a.topBit j+1)) => charge r j p t z Y i l (cloud x)
    (∀ i, Integrable (F i) μ) ∧
      (∑ i ∈ indices r j X, ∫ x, F i x ∂μ) = (r.incoming j p z t Y l (r.flow j t)).toReal := by
  intro μ F
  rw [← amount_sum sub] at fin ⊢
  have finite (i) : amount r j p t z Y i l ≠ ⊤ := by
    by_cases h : fits r j Y i
    · exact ENNReal.sum_ne_top.mp fin i (mem_indices.mpr (fits_mono sub h))
    rw [amount_off h]
    exact ENNReal.zero_ne_top
  constructor
  · intro i
    refine (lintegral_ofReal_ne_top_iff_integrable (m i).aestronglyMeasurable
      (ae_of_all μ fun x => charge_nonneg ..)).mp ?_
    rw [reference_eq (f := fun A => ENNReal.ofReal (charge r j p t z Y i l A))
      (m i).ennreal_ofReal]
    exact finite i
  rw [ENNReal.toReal_sum fun i _ => finite i]
  exact Finset.sum_congr rfl fun i _ => reference_real (f := charge r j p t z Y i l)
    (fun _ => charge_nonneg ..) (m i)

end Orient.Evo.Flow.Mass
