import SunHu.DefPeriod
import LJLow.CrBoxArea

/-! Fundamental cell integration for the periodized minorant.
The rows integrate to the full Euclidean mass of the original kernel. -/
open LJ LJ.Low MeasureTheory Real
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Defect.Kernel

variable {M : ℝ}

theorem fundamental (p : 0 < M) :
    IsAddFundamentalDomain (period M) (cell0 M) volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_cell0 _).nullMeasurableSet ?_
  intro x
  obtain ⟨v,h,u⟩ := cell0_unique p x
  refine ⟨⟨-(triHom M v),neg_mem (AddMonoidHom.mem_range.mpr ⟨v,rfl⟩)⟩,?_,?_⟩
  · change -triPoint M v + x ∈ cell0 M
    rw [add_comm,←sub_eq_add_neg]
    exact h
  · rintro ⟨_,i,rfl⟩ hi
    have a : x - triPoint M (-i) ∈ cell0 M := by
      change x - (triHom M) (-i) ∈ cell0 M
      rw [map_neg,sub_neg_eq_add,add_comm]
      exact hi
    have e := u _ a
    apply Subtype.ext
    change triHom M i = -triHom M v
    rw [←e,map_neg,neg_neg]

def site (p : 0 < M) : Index ≃ ↥(period M) :=
  Equiv.ofInjective (triHom M) (Low.triPoint_injective p)

theorem integrate {F : Plane → ℝ} (p : 0 < M) (h : Integrable F) :
    (∫ x, F x) = ∑' i, ∫ x in cell0 M, F (x + triHom M i) := by
  let := Countable.of_equiv Index (site p)
  rw [(fundamental p).integral_eq_tsum'' F h,←(site p).tsum_eq]
  apply tsum_congr
  intro i
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change F (triHom M i + x) = _
  rw [add_comm]

theorem integrate_enorm {F : Plane → ℝ} (p : 0 < M) (h : Integrable F) :
    Summable (fun i => ∫ x in cell0 M, ‖F (x+triHom M i)‖) := by
  let := Countable.of_equiv Index (site p)
  have k := h.lintegral_lt_top
  have e := (fundamental p).lintegral_eq_tsum''
    (fun z => ENNReal.ofReal ‖F z‖)
  rw [←(site p).tsum_eq] at e
  have t := h.norm.lintegral_lt_top
  rw [e] at t
  apply (ENNReal.summable_toReal t.ne).congr
  intro i
  simp only [show ∀ x : Plane, site p i +ᵥ x = x+triHom M i from
    fun x => add_comm (triHom M i) x]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
    ((h.comp_add_right _).norm.integrableOn.aestronglyMeasurable)).symm

theorem unfolded {F : Plane → ℝ} (p : 0 < M) (h : Integrable F) :
    (∫ x in cell0 M, ∑' i, F (x+triHom M i)) = ∫ z, F z := by
  have t := hasSum_integral_of_summable_integral_norm
    (F:=fun i x => F (x+triHom M i)) (fun i => (h.comp_add_right _).integrableOn)
    (integrate_enorm p h)
  exact t.tsum_eq.symm.trans (integrate p h).symm

theorem row_mass {H : Plane → ℝ} (p : 0 < M) (h : Integrable H) (x : Plane) :
    (∫ y in cell0 M, periodized H (triHom M) x y) = ∫ y, H y := by
  have a := unfolded p (h.comp_sub_left x)
  rw [integral_sub_left_eq_self] at a
  apply Eq.trans _ a
  apply integral_congr_ae
  apply ae_of_all
  intro y
  rw [periodized,←(Equiv.neg Index).tsum_eq]
  apply tsum_congr
  intro i
  simp only [Equiv.neg_apply,map_neg]
  congr 1
  abel

end SunHu.Defect.Kernel
