import Order.RadiusRatio
import Order.FlatCap

/-! Simultaneous variation of the reference offset and the displacement.
Only the transition annulus requires differentiating a ratio of lengths. -/
noncomputable section
open LJ Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

lemma cap_ratio {x y : ℝ} (hx : 0 < x) : cap x y = 1-step01 (y/x-1) := by
  rw [step_other,cap,fall]
  congr 1
  rw [show 2*x-x = x by ring]
  field_simp
  ring

theorem moving_cap : ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧
    ∀ N : ℝ, 1 ≤ N → ∀ {r D : ℝ}, 0 < r → 0 < D →
    ∀ x y u v : Plane, 0 < ‖x‖ → ‖u‖ ≤ D*‖x‖ → ‖v‖ ≤ D*(r*‖x‖) →
    let A := K*(1+log N)^m*D
    let f := fun t : ℝ => cap (r*‖x+t • u‖) ‖y+t • v‖
    ∃ d e, Line f d e ∧ |d| ≤ A*(1-f 0+N⁻¹) ∧ |e| ≤ A^2*(1-f 0+N⁻¹) := by
  obtain ⟨K,m,hk,step⟩ := flat_cap
  refine ⟨K,m,hk,?_⟩
  intro N hn r D hr hd x y u v hx hu hv A f
  have H : 0 < N := zero_lt_one.trans_le hn
  have kp := zero_lt_one.trans_le hk
  have nn := log_nonneg hn
  have an : 0 ≤ A := by unfold A; positivity
  have q : 0 ≤ 1-f 0+N⁻¹ := add_nonneg (sub_nonneg.mpr (step_unit _).2) (by positivity)
  have cx : ContinuousAt (fun t : ℝ => r*‖x+t • u‖) 0 := by fun_prop
  have cy : ContinuousAt (fun t : ℝ => ‖y+t • v‖) 0 := by fun_prop
  have pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < r*‖x+t • u‖ :=
    cx.eventually (lt_mem_nhds (by simpa using mul_pos hr hx))
  have off (c : ℝ) (h : f =ᶠ[𝓝 0] fun _ => c) :
      ∃ d e, Line f d e ∧ |d| ≤ A*(1-f 0+N⁻¹) ∧ |e| ≤ A^2*(1-f 0+N⁻¹) :=
    ⟨0,0,(Line.const c).congr h,by rw [abs_zero]; positivity,by rw [abs_zero]; positivity⟩
  rcases lt_or_ge ‖y‖ (r*‖x‖) with lo|lo
  · apply off 1
    filter_upwards [pos,(cx.sub cy).eventually (lt_mem_nhds
      (by simpa using sub_pos.mpr lo : 0 < r*‖x+(0:ℝ) • u‖ - ‖y+(0:ℝ) • v‖))] with t ht h
    exact fall_one (by linarith only [ht]) (sub_pos.mp h).le
  rcases lt_or_ge (2*(r*‖x‖)) ‖y‖ with hi|hi
  · apply off 0
    filter_upwards [pos,(cy.sub (cx.const_mul 2)).eventually (lt_mem_nhds
      (by simpa using sub_pos.mpr hi : 0 < ‖y+(0:ℝ) • v‖ - 2*(r*‖x+(0:ℝ) • u‖)))] with t ht h
    exact fall_zero (by linarith only [ht]) (sub_pos.mp h).le
  obtain ⟨d,e,line,db,eb⟩ := radius_ratio hr hx lo hi hd hu hv
  obtain ⟨b,c,jet,first,second⟩ := step N hn line hd db eb
  have eq : f =ᶠ[𝓝 0] fun t => 1-step01 (‖y+t • v‖/(r*‖x+t • u‖)-1) :=
    pos.mono fun _ ht => cap_ratio ht
  refine ⟨b,c,jet.congr eq,?_⟩
  rw [eq.self_of_nhds,sub_sub_cancel]
  exact ⟨first,second⟩

end Orient.Vib.Mod
