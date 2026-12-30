import SunHu.PeriodMoment
import LJLow.TorusE

/-! Centred triangular period, locally finite lift and Borel structure.
The lift is defined on the whole labelled sector, even on diagonals. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Spec
open Filter Set MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Period

variable {R : ℝ} {k : ℕ}

theorem outer_radius (h : 0 < R) (x : Plane) (hx : x ∈ cell0 R) :
    ‖x‖ ≤ 9*R/10 := by
  obtain ⟨⟨u,v⟩,w,t⟩ := hx
  have e : c1 R x ^ 2 + c1 R x*c2 R x + c2 R x ^ 2 ≤ 3/4 := by
    nlinarith [sq_nonneg (c1 R x-c2 R x)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_cell h]
  linarith [sq_nonneg R,mul_le_mul_of_nonneg_left e (sq_nonneg R)]

def rhombus (h : 0 < R) : Cell where
  W := ⟨cell0 R,measurableSet_cell0 R,R,fun _ m =>
    mem_closedBall_zero_iff.mpr (cell0_norm h m)⟩
  R := R
  pos := h
  outside := outer_radius h
  inside := fun _ x => mem_cell0 h (mem_closedBall_zero_iff.mp x)

theorem representatives (h : 0 < R) (x : Plane) :
    ∃! a : Site, a ∈ (⊤ : AddSubgroup Site) ∧ x + triPoint R a ∈ cell0 R := by
  have neg (a : Site) : triPoint R (-a) = -triPoint R a := by
    simpa [triPoint_zero'] using triPoint_sub' R 0 a
  obtain ⟨p,hp,t⟩ := cell0_unique h x
  refine ⟨-p,⟨AddSubgroup.mem_top _,?_⟩,?_⟩
  · rwa [neg,←sub_eq_add_neg]
  intro y u
  have e := t (-y) (by simpa only [neg,sub_neg_eq_add] using u.2)
  exact (neg_eq_iff_eq_neg.mp e)

def place (R : ℝ) (x : Fin k → Plane) (i : Fin k × Site) := x i.1 + triPoint R i.2
def lift (h : 0 < R) (x : Fin k → Plane) : Config :=
  ⟨Set.range (place R x),fun r => by
    let A (i : Fin k) := {p : Site | ‖-x i-triPoint R p‖ ≤ max r 0}
    have m (i) : (A i).Finite := finite_sites_ball h _ _ (le_max_right _ _)
    refine ((finite_univ (α:=Fin k)).biUnion (t:=fun i => (fun p => x i+triPoint R p) '' A i)
      (fun i _ => (m i).image _)).subset ?_
    rintro _ ⟨⟨⟨i,p⟩,rfl⟩,b⟩
    refine Set.mem_biUnion (mem_univ i) ⟨p,?_,rfl⟩
    change ‖-x i-triPoint R p‖ ≤ max r 0
    rw [show -x i-triPoint R p = -(x i+triPoint R p) by abel,norm_neg]
    exact le_max_of_le_left (mem_closedBall_zero_iff.mp b)⟩

theorem measurable_points {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    {X : α → Config} {f : α → ι → Plane} (m : ∀ i, Measurable fun a => f a i)
    (eq : ∀ a, (X a).1 = range (f a)) : Measurable X := by
  obtain ⟨u,mono,t⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  let P (n : ℕ) (a : α) := blank.add (fun i : Fin (u n).card => f a ((u n).equivFin.symm i).val)
  have pm (n) : Measurable (P n) :=
    (add_section blank _).comp (Measurable.of_eval fun _ => m _)
  have e (n a) : (P n a).1 = f a '' (u n) := by
    ext x
    simp only [P,Config.add,blank,mem_union,mem_empty_iff_false,or_false,
      mem_range,mem_image,Finset.mem_coe]
    refine ⟨?_,?_⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,Subtype.property _,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨(u n).equivFin ⟨i,h⟩,by simp⟩
  have cover (a : α) : (X a).1 = ⋃ n, (P n a).1 := by
    simp_rw [eq,e]
    refine Subset.antisymm ?_ (iUnion_subset fun _ => image_subset_range _ _)
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,b⟩ := (t.eventually (eventually_ge_atTop ({i} : Finset ι))).exists
    exact mem_iUnion.mpr ⟨n,i,b (Finset.mem_singleton_self _),rfl⟩
  apply Config.measurable_of_meas
  intro B b
  have c (a : α) : (X a).meas B = ⨆ n, (P n a).meas B := by
    have inc : Monotone (fun n => B ∩ (P n a).1) := by
      intro i j h
      simp only [e]
      exact inter_subset_inter_right _ (image_mono (mono h))
    simp_rw [Config.meas_apply _ b,cover a,inter_iUnion]
    exact inc.measure_iUnion
  simp_rw [c]
  exact Measurable.iSup fun n => Config.measurable_meas_set (pm n) (measurable_snd b)

theorem lift_meas (h : 0 < R) (k : ℕ) : Measurable (fun x : Fin k → Plane => lift h x) :=
  measurable_points (f:=place R) (fun i => (measurable_pi_apply i.1).add_const _) (fun _ => rfl)




theorem lift_inner (h : 0 < R) {x : Fin k → Plane} (a : ∀ i, x i ∈ cell0 R) :
    (lift h x).inn (cell0 R) = blank.add x := by
  apply Config.ext'
  ext y
  rw [Config.inn_carrier]
  simp only [lift,place,blank,Config.add,mem_union,mem_empty_iff_false,or_false,mem_inter_iff,
    mem_range]
  constructor
  · rintro ⟨⟨⟨i,j⟩,rfl⟩,m⟩
    have e := (representatives h (x i)).unique
      (y₁:=j) (y₂:=0) ⟨AddSubgroup.mem_top _,m⟩ ⟨AddSubgroup.mem_top _,by
        simpa [triPoint_zero'] using a i⟩
    exact ⟨i,by simp [e,triPoint_zero']⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨(i,0),by simp [triPoint_zero']⟩,a i⟩

theorem lift_period (h : 0 < R) (x : Fin k → Plane) (a : Fin k → Site) :
    lift h (fun i => x i + triPoint R (a i)) = lift h x := by
  apply Config.ext'
  ext y
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨(i,a i+j),by simp [place,triPoint_add',add_assoc]⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    refine ⟨(i,j-a i),?_⟩
    simp only [place,triPoint_sub']
    abel

theorem lift_shift (h : 0 < R) (x : Fin k → Plane) (z : Plane) :
    lift h (fun i => x i + z) = (lift h x).shift z := by
  apply Config.ext'
  simp only [Config.shift,lift,←range_comp]
  congr 1
  funext i
  simp only [place,Function.comp_apply]
  abel

theorem translated_integral (h : 0 < R)
    {F : (Fin k → Plane) → ℝ≥0∞}
    (hF : ∀ (a : Fin k → Site) (x : Fin k → Plane),
      F (fun i => x i + triPoint R (a i)) = F x) (z : Plane) :
    (∫⁻ x in Unordered.region (cell0 R) k, F (fun i => x i+z)) =
      ∫⁻ x in Unordered.region (cell0 R) k, F x := by
  let V := (fun y => y-z) ⁻¹' cell0 R
  have m : MeasurableSet V := (measurable_id.sub measurable_const) (measurableSet_cell0 _)
  have q (y : Plane) : ∃! a : Site, a ∈ (⊤ : AddSubgroup Site) ∧
      y + triPoint R a ∈ V := by
    simpa only [V,mem_preimage,show ∀ a : Site, y + triPoint R a - z =
      y - z + triPoint R a from fun _ => by abel] using representatives h (y-z)
  have f := lint_fund (measurableSet_cell0 R) m (representatives h) q
    (F:=F) (fun a => hF (fun i => (a i).val))
  let w := fun _ : Fin k => z
  have e : (fun x => x+w) ⁻¹' {x : Fin k → Plane | ∀ i, x i ∈ V} =
      Unordered.region (cell0 R) k := by
    ext x
    simp [V,w,Unordered.region,Set.mem_pi]
  have b := (measurePreserving_add_right (volume : Measure (Fin k → Plane)) w).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight w).measurableEmbedding F {x | ∀ i, x i ∈ V}
  rw [e] at b
  refine b.trans (f.symm.trans ?_)
  rw [show {x : Fin k → Plane | ∀ i, x i ∈ cell0 R} = Unordered.region (cell0 R) k by
    ext x; simp [Unordered.region,Set.mem_pi]]

end SunHu.Period

