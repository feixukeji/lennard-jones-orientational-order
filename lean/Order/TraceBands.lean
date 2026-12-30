import Order.PlaceSquare
import Order.LevelDual
import Order.ReadPatch
import Order.Parameters

/-! The single-torus trace estimate does not use a comparison of
different volumes. Its constants are uniform in the wall cutoff. -/
noncomputable section
open LJ Finset Real Filter
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

def traceFactor (c : ℝ) := 2*(262144+6144/c)

lemma traceFactor_large {c : ℝ} (hc : 0 < c) : 65536 ≤ traceFactor c := by
  unfold traceFactor
  linarith [show (0:ℝ) < 6144/c by positivity]

variable {M L N : ℕ} {a : Params} {U : Correction} {x c C t : ℝ}

lemma patch_nonempty (M : ℕ) : (square (patchSize M)).Nonempty := by
  rw [← card_pos,square_card]
  exact pow_pos (size_pos _) _

lemma dual_levels (p : Mod.Valid a U x c C L) (hm : 16 ≤ M) (le : M ≤ L)
    (ht : startMass M ≤ t) (pt : 0 < t) (k n : ℕ)
    {f : Lattice → Fin N} {r : Fin N ↪ Sites L} {i : Sites L}
    (h : Covers (square (patchSize M)) f r i)
    {B : ℝ} (hb : traceFactor c ≤ B) (j) (hj : j < rootLevel M+1) :
    (levels M f j).Dual (p.chart k n pt (Mod.embed r))
      (B*variance (2^j) (Cpl.factor M (√(2*t)))) := by
  have cp := p.forms.lo
  have nn : 0 ≤ variance (2^j) (Cpl.factor M (√(2*t))) := by unfold variance; positivity
  have u := level_dual (M := M) f (p.chart k n pt (Mod.embed r)) j
    (show 0 ≤ (262144+6144/c)*variance (2^j) (Cpl.factor M (√(2*t))) by positivity)
    (fun w z _ hv => point_cost p hm le ht (Nat.le_of_lt_succ hj) i k n w z _ (h.evaluate_field w) hv)
  obtain ⟨d,e,b⟩ := u
  rw [← mul_assoc] at e
  exact ⟨d,e.trans (mul_le_mul_of_nonneg_right hb nn),b⟩

theorem trace_regular (p : Mod.Valid a U x c C M) (hm : 16 ≤ M)
    (ht : startMass M ≤ t) (ht' : t ≤ 1) (k n : ℕ) :
    trace (regularBase a U k x n (M := M)) t ≤ 4*traceFactor c*(1-log t) := by
  have mp : 0 < M := by omega
  have pt : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  let S := square (patchSize M)
  let f := number S (patch_nonempty M)
  let i : Sites M := (⟨0,mp⟩,⟨0,mp⟩)
  have fits : Fits S M := square_fits (by have := (scale_bounds hm).1; omega)
  let r := placement mp fits i
  have h : Covers S f r i := covers mp fits i _
  have z := p.trace_bands k n pt r (card_pos.mpr (patch_nonempty M)) (resolution_identity M f)
  rw [z]
  have b := traceFactor_large p.forms.lo
  exact individual_trace _ brascampLieb mp ht ht' (by linarith : 0 ≤ traceFactor c)
    _ (fun j hj => ((scale_bounds hm).2.2 j (by omega)).1) (dual_levels p hm le_rfl ht pt k n h le_rfl)

theorem trace_original (p : Mod.Valid a U x c C M) (hm : 16 ≤ M)
    (ht : startMass M ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    trace (base (convexEnergy a U k x M)) t ≤ 4*traceFactor c*(1-log t) := by
  have mp : 0 < M := by omega
  have pt : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  exact le_of_tendsto ((regularization p.margin p.reg.choose_spec k M).trace_limit
    (base_weight p.margin p.reg.choose_spec k M) pt)
    (.of_forall (trace_regular p hm ht ht' k))

theorem trace_low (w : Window) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ U H, Regular a.η H U → PlaneNorm a.η U a.normBudget →
      ∀ k x, x ∈ interval a.w → ∀ M ≥ 16, ∀ t, startMass M ≤ t → t ≤ 1 →
      trace (base (convexEnergy a U k x M)) t ≤ B*(1-log t) := by
  obtain ⟨c,C,hc,_,forms⟩ := Mod.complete_forms w
  refine ⟨4*traceFactor c,by linarith [traceFactor_large hc],?_⟩
  filter_upwards [forms] with a p
  exact fun U H reg norm k x hx M hm t ht hi =>
    trace_original (p _ H reg norm x hx M (by omega)) hm ht hi k

end Orient.Vib.Block
