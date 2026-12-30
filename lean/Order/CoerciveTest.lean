import Order.LiftedMass
import Order.ShortForm

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem coercive_test {D S : Finset Lattice} {L M : ℕ} (p : Frame D L)
    (inc : S ⊆ D) {ζ : Lattice → ℝ} (one : ∀ v ∈ S, ζ v = 1)
    (P : Patch) {A c t Q : ℝ} (ha : 2 ≤ A) (ac : 6 ≤ A*c)
    (hm : 0 < M) (ht : startMass M ≤ t) (pt : 0 < t)
    (low : c*Mod.edges (p.lift ζ • p.extend P) ≤ Q) :
    let m := √(2*t)
    let u := components D P
    let h := cutoff D ζ
    let b := weight M m
    Swap.Str.gradient S P + b*Swap.Str.mass₂ S P + b*normSq (h*u) ≤
      A*Q + A*m^2*normSq (h*u) := by
  intro m u h b
  obtain ⟨_,sq,edge,mass⟩ := lifted_mass p inc one P
  have ap : 0 < A := by linarith
  have first : Swap.Str.gradient S P ≤ A*Q := by
    refine edge.trans ((mul_le_mul_of_nonneg_right ac (Mod.edges_nn _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low ap.le
  have e : b = m^2 := (Mod.large_mass hm ht).2.trans (sq_sqrt (by positivity)).symm
  have nb : 0 ≤ b := e.symm ▸ sq_nonneg _
  have nn : 0 ≤ normSq (h*u) := sum_nonneg fun _ _ => sq_nonneg _
  rw [← e]
  change Swap.Str.mass₂ S P ≤ normSq (h*u) at mass
  linarith only [first,mul_le_mul_of_nonneg_left mass nb,
    mul_le_mul_of_nonneg_right ha (mul_nonneg nb nn)]

end Orient.Vib.Block
