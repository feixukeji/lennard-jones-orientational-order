import Orient.Evo.Packing
import Orient.Measurable

/-! Measurability of periodic lifting and the separated sector in the original
configuration σ-algebra. The translate index can be recovered at seam points. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Period
variable (p : Period)

lemma unique_shift {y : Plane} {u v : Lattice}
    (hu : y - p.shift u ∈ p.domain) (hv : y - p.shift v ∈ p.domain) : u = v :=
  ((p.mem_shift_iff _ _).mp hu).trans ((p.mem_shift_iff _ _).mp hv).symm

lemma central_lift (S : Config) : p.central (p.lift S) = p.central S := by
  ext x
  simp only [central,lift,mem_inter_iff,mem_iUnion,mem_range]
  constructor
  · rintro ⟨⟨y,hy,v,rfl⟩,hx⟩
    have h : v = 0 := p.unique_shift (y := p.shift v + y)
      (by simpa using hy.2) (by simpa [p.shift_zero] using hx)
    rw [h,p.shift_zero,zero_add]
    exact hy
  · exact fun h => ⟨⟨x,h,0,by rw [shift_zero,zero_add]⟩,h.2⟩

lemma lift_measurable : Measurable p.lift := by
  refine Config.measurable_of_meas fun B hB => ?_
  let D := fun v : Lattice => {x | p.shift v + x ∈ B} ∩ p.domain
  have d (v) : MeasurableSet (D v) :=
    ((measurable_const.add measurable_id) hB).inter p.domain_measurable
  have eq (S : Config) : (p.lift S).meas B = ∑' v, S.meas (D v) := by
    let T := fun v => (fun x => p.shift v + x) '' (D v ∩ S.val)
    have fin (v) : (T v).Finite := ((p.central_finite S).subset
      (show D v ∩ S.val ⊆ p.central S from fun _ h => ⟨h.2,h.1.2⟩)).image _
    have e : B ∩ (p.lift S).val = ⋃ v, T v := by
      ext x
      simp only [lift,T,D,mem_iUnion,mem_range,mem_inter_iff,mem_image,mem_ofPred_eq]
      constructor
      · rintro ⟨h, y, hy, v,rfl⟩
        exact ⟨v,y,⟨⟨h,hy.2⟩,hy.1⟩,rfl⟩
      · rintro ⟨v,y,⟨⟨h,hy⟩,hy'⟩,rfl⟩
        exact ⟨h,y,⟨hy',hy⟩,v,rfl⟩
    have dis : Pairwise (Function.onFun Disjoint T) := by
      intro u v n
      apply disjoint_left.mpr
      rintro x ⟨y,hy,e⟩ ⟨z,hz,f⟩
      exact n (p.unique_shift (y := x) (by rw [← e,add_sub_cancel_left]; exact hy.1.2)
        (by rw [← f,add_sub_cancel_left]; exact hz.1.2))
    rw [(p.lift S).meas_apply hB]
    rw [e,measure_iUnion dis (fun v => (fin v).measurableSet)]
    exact tsum_congr fun v => by
      rw [S.meas_apply (d v)]
      exact Measure.count_injective_image (add_right_injective (p.shift v)) _
  simp only [eq]
  exact Measurable.tsum fun v =>
    Config.measurable_meas_set (c := id) (B := fun _ => D v) measurable_id (measurable_snd (d v))

end Orient.Period

namespace Orient.Evo

lemma distinct_measurable (p : Period) (η : ℝ) :
    MeasurableSet {S : Config | distinct p η S} := by
  have e : {S : Config | distinct p η S} = {S : Config | ∃ x ∈ S.val,
      ∃ y ∈ S.val, x ∈ p.domain ∧ y ∈ p.domain ∧ x ≠ y ∧ sepDist p x y ≤ η}ᶜ := by
    ext S
    simp only [distinct,Period.central,mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
    constructor
    · rintro h ⟨x,hx,y,hy,xd,yd,n,u⟩
      exact (h x ⟨hx,xd⟩ y ⟨hy,yd⟩ n).not_ge u
    · intro h x hx y hy n
      exact lt_of_not_ge fun u => h ⟨x,hx.1,y,hy.1,hx.2,hy.2,n,u⟩
  rw [e]
  apply MeasurableSet.compl
  refine exists_point (c := id) measurable_id (exists_point (c := Prod.fst) measurable_fst ?_)
  have mx : Measurable fun z : (Config × Plane) × Plane => z.1.2 :=
    measurable_snd.comp measurable_fst
  have my : Measurable fun z : (Config × Plane) × Plane => z.2 := measurable_snd
  have md : Measurable fun z : (Config × Plane) × Plane => sepDist p z.1.2 z.2 :=
    Measurable.iInf fun v => ((mx.sub my).add_const (p.shift v)).norm
  exact (mx p.domain_measurable).inter ((my p.domain_measurable).inter
    ((measurableSet_eq_fun mx my).compl.inter (measurableSet_le md measurable_const)))

lemma plain_mem (p : Period) (S : Config) (x : Plane × Bits) :
    x ∈ plain S p ↔ x.1 ∈ p.central S ∧ x.2 = ∅ := by
  rcases x with ⟨x,b⟩
  simp [plain,eq_comm]

lemma plain_sep (p : Period) (η : ℝ) (S : Config) :
    separated p η (plain S p) ↔ distinct p η S := by
  constructor
  · intro h x hx y hy ne
    exact h (x,∅) ((plain_mem p S _).mpr ⟨hx,rfl⟩) (y,∅)
      ((plain_mem p S _).mpr ⟨hy,rfl⟩) (fun e => ne (congrArg Prod.fst e))
  intro h x hx y hy ne
  obtain ⟨a,b⟩ := (plain_mem p S x).mp hx
  obtain ⟨c,d⟩ := (plain_mem p S y).mp hy
  exact h _ a _ c (fun e => ne (Prod.ext e (b.trans d.symm)))

lemma plain_card (p : Period) (S : Config) : (plain S p).card = (p.central S).ncard := by
  rw [plain,Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),
    ncard_eq_toFinset_card _ (p.central_finite S)]

end Orient.Evo
