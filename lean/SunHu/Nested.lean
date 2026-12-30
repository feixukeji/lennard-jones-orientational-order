import SunHu.Disintegrate

/-! Splitting the energy between a smaller window and its complement
inside a larger window. -/
open LJ LJ.Local SunHu.Cutoff MeasureTheory Finset Filter
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec
variable {X : Config} {p : Powers} {U V W : Window}

theorem finite_extension {Y : Config} (h : Decays p X) {A : Set Plane}
    (fin : A.Finite) (sub : Y.1 ⊆ A ∪ X.1) : Decays p Y := by
  let f := Low.dcy p.n
  have m : Summable (X.1.indicator f) :=
    hasSum_subtype_iff_indicator.mp (show HasSum (f ∘ (Subtype.val : X.1 → Plane)) _
      from Summable.hasSum h) |>.summable
  have a : Summable (A.indicator f) :=
    summable_of_ne_finset_zero (s:=fin.toFinset) (fun y hy =>
      Set.indicator_of_notMem (by simpa using hy) _)
  have c : Summable (Y.1.indicator f) := by
    apply Summable.of_nonneg_of_le (Set.indicator_nonneg fun x _ => (Low.dcy_pos _ _).le) _ (a.add m)
    intro y
    by_cases k : y ∈ Y.1
    · rw [Set.indicator_of_mem k]
      rcases sub k with r|r
      · rw [Set.indicator_of_mem r]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun x _ => (Low.dcy_pos _ _).le) _)
      · rw [Set.indicator_of_mem r]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun x _ => (Low.dcy_pos _ _).le) _)
    · rw [Set.indicator_of_notMem k]
      exact add_nonneg (Set.indicator_nonneg (fun x _ => (Low.dcy_pos _ _).le) _)
        (Set.indicator_nonneg (fun x _ => (Low.dcy_pos _ _).le) _)
  exact (hasSum_subtype_iff_indicator.mpr c.hasSum).summable

theorem add_decays (h : Decays p X) {k : ℕ} (x : Fin k → Plane) : Decays p (X.add x) :=
  finite_extension h (Set.finite_range x) Set.Subset.rfl

structure Division (W U V : Window) : Prop where
  union : W.carrier = U.carrier ∪ V.carrier
  disjoint : Disjoint U.carrier V.carrier

namespace Division
variable (d : Division W U V)
include d

theorem drop (X : Config) : (X.out V.carrier).out U.carrier = X.out W.carrier := by
  apply Config.ext'
  ext x
  simp [Config.out,d.union]
  tauto

theorem points (X : Config) :
    W.points X = U.points X ∪ V.points X ∧ Disjoint (U.points X) (V.points X) ∧
    U.points (X.out V.carrier) = U.points X := by
  refine ⟨?_,?_,?_⟩
  · ext x
    simp only [Window.mem_points,mem_union,d.union,Set.mem_union]
    tauto
  · refine disjoint_left.mpr fun x a b => Set.disjoint_left.mp d.disjoint
      ((Window.mem_points _ _ _).mp a).2 ((Window.mem_points _ _ _).mp b).2
  · ext x
    rw [Window.mem_points,Window.mem_points]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,Set.disjoint_left.mp d.disjoint h.2⟩,h.2⟩⟩

theorem field_split (h : Decays p X) (y : Plane) :
    field p (X.out V.carrier) y =
      (∑ x ∈ U.points X, p.potential ‖y-x‖) + field p (X.out W.carrier) y := by
  have e := sum_inside (X.out V.carrier) U (f:=fun z => p.potential ‖y-z‖)
    (Decays.vsum _ (dout h _) y)
  rw [(d.points X).2.2,d.drop] at e
  exact e

theorem energy_split (h : Decays p X) :
    energy p W X = energy p U (X.out V.carrier) + energy p V X := by
  obtain ⟨e,a,b⟩ := d.points X
  have swap : (∑ x ∈ U.points X, ∑ y ∈ V.points X, p.potential ‖x-y‖) =
      ∑ y ∈ V.points X, ∑ x ∈ U.points X, p.potential ‖y-x‖ := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [norm_sub_rev x y]
  simp only [Cutoff.energy,e,sum_union a,b,d.drop,d.field_split h,sum_add_distrib,swap]
  ring

end Division

def factor (p : Powers) (β μ : ℝ) (W : Window) (S : Config) :=
  ENNReal.ofReal (Real.exp (-β*(energy p W S - μ*(W.points S).card)))

theorem factor_meas (p : Powers) (β μ : ℝ) (W : Window) :
    Measurable (factor p β μ W) :=
  (measurable_const.mul ((energy_meas _ _).sub
    (measurable_const.mul W.measurable_card))).exp.ennreal_ofReal

theorem Division.factor_split (d : Division W U V) (h : Decays p X) (β μ : ℝ) :
    factor p β μ W X = factor p β μ U (X.out V.carrier)*factor p β μ V X := by
  obtain ⟨a,b,c⟩ := d.points X
  unfold factor
  rw [d.energy_split h,a,card_union_of_disjoint b,c,Nat.cast_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  ring_nf

end SunHu.Spec

