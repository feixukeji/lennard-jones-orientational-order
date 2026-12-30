import SunHu.Observables

/-! The original squared-length statistic on q-good stars, evaluated
at the original spacing. Its units are per observed unit square. -/
open LJ LJ.Local MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace SunHu

def bonds (s : Finset Plane) : Finset Plane :=
  s ∪ s.biUnion (fun x =>
    (s.filter fun y => x ≠ y ∧ ∀ z ∈ s, ¬inArc (ray x) (ray y) (ray z)).image (·-x))

theorem bonds_iff {l q t : ℝ} {s : Finset Plane} (h : regular l q s) :
    regular l t s ↔ ∀ v ∈ bonds s, lengthOK l t v := by
  constructor
  · intro e v hv
    rcases mem_union.mp hv with k|k
    · exact (e.2 v k).1
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp k
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨hy,ne,c⟩ := mem_filter.mp hy
    exact (((e.2 x hx).2 y hy).resolve_left ne).2 c
  · intro e
    refine ⟨h.1,fun x hx => ⟨e _ (mem_union.mpr (.inl hx)),?_⟩⟩
    intro y hy
    by_cases f : x = y
    · exact .inl f
    refine .inr ⟨(((h.2 _ hx).2 _ hy).resolve_left f).1,fun c => e _ ?_⟩
    exact mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,f,c⟩,rfl⟩⟩))

def errors (l : ℝ) (s : Finset Plane) := insert 0 ((bonds s).image (fun v => |‖v‖^2/l^2-1|))
def largest (l : ℝ) (s : Finset Plane) :=
  (errors l s).max' (by exact ⟨0,mem_insert_self _ _⟩)

def delta (l q : ℝ) (S : Config) :=
  if good l q S then largest l ((ringWindow l).points S) else 0

theorem delta_nn (l q : ℝ) (S : Config) : 0 ≤ delta l q S := by
  unfold delta
  split
  · exact Finset.le_max' _ _ (mem_insert_self _ _)
  · exact le_rfl

theorem delta_cut {l q t : ℝ} (ht : 0 ≤ t) (S : Config) :
    delta l q S ≤ t ↔ ¬good l q S ∨ good l t S := by
  by_cases e : good l q S
  · rw [delta,ite_eq_left e,largest]
    erw [Finset.max'_le_iff]
    have h := bonds_iff (t:=t) (show regular l q ((ringWindow l).points S) from e)
    simp only [errors,forall_mem_insert,forall_mem_image,ht,true_and,e,not_true_eq_false,
      false_or]
    exact h.symm
  · simp [delta,e,ht]

theorem delta_meas (l q : ℝ) : Measurable (delta l q) := by
  apply measurable_of_Iic
  intro t
  by_cases a : 0 ≤ t
  · change MeasurableSet {S | delta l q S ≤ t}
    simp_rw [delta_cut a]
    exact (good_meas l q).compl.union (good_meas l t)
  · have e : delta l q ⁻¹' Set.Iic t = ∅ := Set.eq_empty_of_forall_notMem
      (fun S h => a ((delta_nn l q S).trans h))
    rw [e]
    exact MeasurableSet.empty

def strain (l q : ℝ) (X : Config) :=
  ∑ x ∈ (tile 1).points X, delta l q (X.shift (-x))^2

theorem strain_bounds (l : ℝ) {q : ℝ} (hq : 0 ≤ q) (X : Config) :
    0 ≤ strain l q X ∧ strain l q X ≤ q^2*Count 1 X := by
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  have h (S) : delta l q S ≤ q := (delta_cut hq S).mpr (Classical.em _).symm
  have a := sum_le_card_nsmul ((tile 1).points X) (fun x => delta l q (X.shift (-x))^2)
    (q^2) (fun _ _ => pow_le_pow_left₀ (delta_nn _ _ _) (h _) 2)
  simpa only [strain,nsmul_eq_mul,Count,Nat.cast_one,mul_comm] using a

theorem strain_meas (l q : ℝ) : Measurable (strain l q) :=
  Cutoff.rsum _ measurable_id (f:=fun X x => delta l q (X.shift (-x))^2)
    (((delta_meas l q).comp (Config.measurable_shift.comp
      (measurable_fst.prodMk measurable_snd.neg))).pow_const _)

theorem strain_local (l q : ℝ) : Spec.Depends (strain l q) := by
  refine ⟨2+|1.3*l|,?_⟩
  intro X Y e
  apply sum_congr (e.points (tile 1) (by change 2*1 ≤ _; linarith [abs_nonneg (1.3*l)]))
  intro x hx
  have b : ‖x‖ ≤ 2 := by
    simpa [tile] using mem_closedBall_zero_iff.mp
      ((tile 1).bounded ((Window.mem_points _ _ _).mp hx).2)
  have t := (e.shift (y:=x) (u:=1.3*l)
    (by linarith [le_abs_self (1.3*l)])).points (ringWindow l) le_rfl
  simp only [delta,good,t]
  rfl

end SunHu

