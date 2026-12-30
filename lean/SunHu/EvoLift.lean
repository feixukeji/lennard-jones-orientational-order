import SunHu.EvoSchedule
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Real-space averaging of a joint law over an arbitrary periodic
fundamental window. Both the retained and the original configurations
are shifted by the same uniform point. -/
open LJ LJ.Local MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Pointwise Classical
noncomputable section
namespace SunHu.Evo

structure Period where
  Γ : AddSubgroup Plane
  [countable : Countable Γ]
  W : Window
  vol : 0 < volume W.carrier
  tile : ∀ x : Plane, ∃! g : Γ, (g:Plane) + x ∈ W.carrier
  finite : ∀ r : ℝ, {g : Γ | ‖(g:Plane)‖ ≤ r}.Finite

attribute [instance] Period.countable

namespace Period
variable (p : Period)

def area := volume.real p.W.carrier

theorem finite_vol : volume p.W.carrier ≠ ⊤ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono p.W.bounded)

theorem area_pos : 0 < p.area := ENNReal.toReal_pos p.vol.ne' p.finite_vol

theorem fundamental : IsAddFundamentalDomain p.Γ p.W.carrier volume :=
  IsAddFundamentalDomain.mk' p.W.borel.nullMeasurableSet p.tile

theorem canonical {g h : p.Γ} {x y : Plane} (a : x ∈ p.W.carrier) (b : y ∈ p.W.carrier)
    (e : (g:Plane)+x = (h:Plane)+y) : g = h ∧ x = y := by
  have d : ((g-h : p.Γ) : Plane)+x = y := by
    rw [AddSubgroup.coe_sub]
    linear_combination (norm:=module) e
  have l := (p.tile x).unique (show ((g-h : p.Γ) : Plane)+x ∈ p.W.carrier from d.symm ▸ b)
    (show ((0:p.Γ):Plane)+x ∈ p.W.carrier by simpa)
  have w := sub_eq_zero.mp l
  rw [w] at e
  exact ⟨w,add_left_cancel e⟩

def extend (X : Config) : Config :=
  ⟨{z | ∃ x ∈ p.W.points X, ∃ g : p.Γ, (g:Plane)+x = z}, fun r => by
    let G := {g : p.Γ | ‖(g:Plane)‖ ≤ r+p.W.bound}
    have h : G.Finite := p.finite _
    let f := fun g : p.Γ => (fun x => (g:Plane)+x) '' (p.W.points X : Set Plane)
    apply (h.biUnion (t:=f) fun _ _ => (p.W.points X).finite_toSet.image _).subset
    rintro _ ⟨⟨x,i,g,rfl⟩,m⟩
    have b := mem_closedBall_zero_iff.mp (p.W.bounded ((Window.mem_points _ _ _).mp i).2)
    have e := norm_sub_le ((g:Plane)+x) x
    rw [add_sub_cancel_right] at e
    have t : g ∈ G := by
      change ‖(g:Plane)‖ ≤ _
      linarith [mem_closedBall_zero_iff.mp m]
    exact Set.mem_iUnion.mpr ⟨g,Set.mem_iUnion.mpr ⟨t,x,i,rfl⟩⟩⟩

theorem inside (X : Config) : (p.extend X).inn p.W.carrier = X.inn p.W.carrier := by
  apply Config.ext'
  ext z
  rw [Config.inn_carrier,Config.inn_carrier]
  constructor
  · rintro ⟨⟨x,hx,g,e⟩,hz⟩
    have a := (Window.mem_points _ _ _).mp hx
    have b := p.canonical (h:=0) a.2 hz (by simpa using e)
    exact b.2 ▸ a
  · rintro ⟨a,b⟩
    exact ⟨⟨z,(Window.mem_points _ _ _).mpr ⟨a,b⟩,0,by simp⟩,b⟩

theorem periodic (X : Config) (g : p.Γ) :
    (p.extend X).shift (g:Plane) = p.extend X := by
  apply Config.ext'
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,i,rfl⟩,rfl⟩
    exact ⟨x,hx,i+g,by rw [AddSubgroup.coe_add];abel⟩
  · rintro ⟨x,hx,i,rfl⟩
    exact ⟨_,⟨x,hx,i-g,rfl⟩,by rw [AddSubgroup.coe_sub];abel⟩

theorem lift_int (X : Config) (F : Plane → ℝ≥0∞) :
    ∫⁻ z, F z ∂(p.extend X).meas =
    ∑ x ∈ p.W.points X, ∑' g : p.Γ, F ((g:Plane)+x) := by
  let b := fun a : (p.W.points X) × p.Γ =>
    (⟨(a.2:Plane)+a.1.val,⟨a.1.val,a.1.2,a.2,rfl⟩⟩ : (p.extend X).1)
  have e : Function.Bijective b := by
    constructor
    · intro u v eq
      have h := p.canonical (g:=u.2) (h:=v.2)
        ((Window.mem_points _ _ _).mp u.1.2).2 ((Window.mem_points _ _ _).mp v.1.2).2
        (congrArg Subtype.val eq)
      exact Prod.ext (Subtype.ext h.2) h.1
    · rintro ⟨z,⟨x,a,g,rfl⟩⟩
      exact ⟨(⟨x,a⟩,g),rfl⟩
  rw [Config.lintegral_meas,←(Equiv.ofBijective b e).tsum_eq]
  exact (ENNReal.tsum_prod (f:=fun x : p.W.points X => fun g : p.Γ =>
    F ((g:Plane)+x.val))).trans ((p.W.points X).tsum_subtype (fun x => ∑' g : p.Γ, F ((g:Plane)+x)))

theorem extend_meas : Measurable p.extend := by
  apply Config.measurable_of_meas
  intro A m
  let F := fun x : Plane => ∑' g : p.Γ, A.indicator (1 : Plane → ℝ≥0∞) ((g:Plane)+x)
  have mf : Measurable F := Measurable.tsum fun _ =>
    (measurable_one.indicator m).comp (measurable_const.add measurable_id)
  have e (X : Config) :
      (p.extend X).meas A = ∫⁻ z in p.W.carrier, F z ∂X.meas := by
    rw [←lintegral_indicator_one m,p.lift_int,Config.meas,Measure.restrict_restrict p.W.borel,
      inter_comm,←Window.coe_points,lintegral_finset]
    simp [F]
  simp_rw [e]
  exact Config.measurable_setLIntegral measurable_id
    (f:=fun _ : Config => F) (mf.comp measurable_snd) p.W.borel

end Period
end SunHu.Evo

