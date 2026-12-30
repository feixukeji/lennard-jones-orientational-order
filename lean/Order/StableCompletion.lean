import Order.JetChoice
import Order.StableCompletionLabels

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

private lemma completion_scale (w : Window) :
    ∀ᶠ a in table w, a.τ ≤ 1/1000 ∧ 1000*K₀ a ≤ a.Lstar := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 7 < 26) 1000,
    knobs_large (by decide : 11 < 26) (1000*(30*(1+Gen.spacing w.m w.n)))] with h t k
  refine .of_forall fun _ _ _ => ⟨show (h 7)⁻¹ ≤ 1/1000 from ?_,k.le⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) t.le

theorem stable_completion (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : Plane) (C A : Cloud) (f : Patch) (o : Bool) (F : Patch),
      let r := run a U
      let I := extend (patch (a.R j) o)
      live a r.spacing j p (z,C,f) A o F →
      (∀ i ∈ I, ‖F i-z‖ ≤ 35*K₀ a*a.R j) ∧
      ∀ u : Map, (∀ x ∈ C ∪ A, ‖u x.1-x.1‖ ≤ ε) →
        separated p a.η (Run.move p u (C ∪ A)) → Ready p (C ∪ A) u →
        carry p I u F ∈ completions a j p (moved r j p z C f u) (Run.move p u A) o := by
  filter_upwards [fill_size w,completion_scale w] with a fill scale
  intro num valid _ U j sp p hp
  have size := fill num valid U j sp
  have long : 1000*K₀ a*a.R j ≤ p.L :=
    (mul_le_mul_of_nonneg_right scale.2 (Nat.cast_nonneg _)).trans hp
  refine ⟨(run a U).spacing j/10000,div_pos size.pos (by norm_num),?_⟩
  intro z C A f o F r I on'
  have h : Stable.Active a r.spacing j p (z,C,f) A o F :=
    ⟨size,scale.1,long,valid.2.2.1,on'.1,on'.2⟩
  refine ⟨fun _ m => h.radius m,fun u small sep ready => ?_⟩
  have shift : Stable.Shift a r.spacing j p (z,C,f) A o F u := ⟨h,small,ready⟩
  exact shift.completion U sep

end Orient.Swap.Jet
