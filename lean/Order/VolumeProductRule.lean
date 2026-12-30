import Order.VolumeProductExp

/-! A common scalar formula for the first coordinate derivative and
the deletion difference of two active branches. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Thin

variable {k : ℕ} {x y : Args k} {o : Op k} {f f' H G : SectorFn k}
  {g g' : Args k → ℝ} {W W' D : ℝ}

lemma activeBranch.nonneg (h : activeBranch o x f g H W) : 0 ≤ W :=
  (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h.2.2.2.2.1 Finset.univ)

namespace Product

private lemma coordinate {i : Fin k} {d : Fin 2}
    (h : activeBranch (i,some d) x f g H W) :
    mixed [(i,some d)] f x Finset.univ =
      mixed [(i,some d)] (fun v _ => g v) x Finset.univ * Real.exp (H x Finset.univ) +
      g x * Real.exp (H x Finset.univ) * mixed [(i,some d)] H x Finset.univ := by
  obtain ⟨_, ⟨s,os,xs,gs⟩, ⟨t,ot,xt,ht⟩, eq, _⟩ := h
  let line := fun u : ℝ => x + u • dir i d
  have lim : Tendsto line (𝓝 0) (𝓝 x) := by
    have hc : Continuous line := by unfold line; fun_prop
    simpa [line] using hc.tendsto 0
  have agree : (fun u => f (line u) Finset.univ) =ᶠ[𝓝 0]
      fun u => g (line u) * Real.exp (H (line u) Finset.univ) :=
    (lim.eventually eq).mono fun _ e => e Finset.univ
  have dg := MixedExp.line_diff (n := 6) (f := fun v _ => g v) os
    (fun _ => gs) xs (dir i d) Finset.univ
  have dh := MixedExp.line_diff (n := 6) ot ht xt (dir i d) Finset.univ
  have prod := (dg.hasDerivAt.mul dh.hasDerivAt.exp).deriv
  simp only [zero_smul, add_zero] at prod
  rw [← mul_assoc (g x)] at prod
  rw [mixed_dir, mixed_dir, mixed_dir]
  exact agree.deriv_eq.trans prod

theorem representation (left : activeBranch o x f g H W) (right : activeBranch o y f' g' G W')
    (same : g x = g' y)
    (diff : mixed [o] (fun v _ => g v) x Finset.univ =
      mixed [o] (fun v _ => g' v) y Finset.univ)
    (close : ∀ T, |H x T - G y T| ≤ D) :
    let m := mixed [o] (fun v _ => g v) x Finset.univ
    let h := mixed [o] H x Finset.univ
    let h' := mixed [o] G y Finset.univ
    ∃ a b, |a-b| ≤ D ∧ |g x| * Real.exp a ≤ W ∧ |g x| * Real.exp b ≤ W' ∧
      |m| * Real.exp a ≤ W ∧ |m| * Real.exp b ≤ W' ∧
      mixed [o] f x Finset.univ - mixed [o] f' y Finset.univ =
        (m*Real.exp a + g x*Real.exp a*h) - (m*Real.exp b + g x*Real.exp b*h') := by
  have l := left.2.2.2.2
  have r := right.2.2.2.2
  rw [← same, ← diff] at r
  rcases o with ⟨i, _|d⟩
  · let A := (Finset.univ : Finset (Fin k))
    let B := A.erase i
    obtain ⟨a,b,ab,wa,wb,eq⟩ := interpolate (close B) (close A)
      (l.1 B) (l.1 A) (r.1 B) (r.1 A)
    have zero : mixed [(i,none)] (fun v _ => g v) x A = 0 := by simp [mixed]
    refine ⟨a, b, ab, wa, wb, ?_, ?_, ?_⟩
    · rw [zero, abs_zero, zero_mul]
      exact left.nonneg
    · rw [zero, abs_zero, zero_mul]
      exact right.nonneg
    rw [zero]
    simp only [mixed, left.2.2.2.1.self_of_nhds, right.2.2.2.1.self_of_nhds, ← same]
    unfold B A at eq
    linear_combination g x * eq
  refine ⟨H x Finset.univ, G y Finset.univ, close _, l.1 _, r.1 _, l.2 _, r.2 _, ?_⟩
  rw [coordinate left, coordinate right, ← same, ← diff]

end Product
end Orient.Evo.Volume
