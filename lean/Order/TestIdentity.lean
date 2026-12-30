import Order.TestWork
import Order.CommonSmooth
import Order.ShortForm

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem work_identity {D : Finset Lattice} {M L : ℕ} {x c C r t A : ℝ} {a : Params}
    {U : Correction} {ζ : Lattice → ℝ} (p : Frame D L) (q : Frame D M)
    (v : Mod.Valid a U x c C L) (w : Mod.Valid a U x c C M) (le : M ≤ L)
    (hb : 1 ≤ listRadius a) (hr : 1 ≤ r) (size : 8*listRadius a*r ≤ M) (ht : 0 < t)
    (safe : Protected D (4*listRadius a*r) ζ) (top n : ℕ)
    (z : Sample (Mod.dim L) (Mod.dim M)) :
    let P := difference p q z
    let h := cutoff D ζ
    let u := components D P
    let X := (Mod.pack L).symm z.1
    let W := p.extend P
    let H := Mod.shortForm a U x r X (X-W)
    let w₀ := p.wallWork a top n r ζ P z.1 - q.wallWork a top n r ζ P z.2
    let g := fun j => p.readForce a U x t top n z.1 j - q.readForce a U x t top n z.2 j
    let R := fun j => A*(p.remainderForce a U x top n r z.1 j -
      q.remainderForce a U x top n r z.2 j)
    A*tested ζ P g = A*(H W (p.testField ζ P) + w₀) +
      A*(√(2*t))^2*normSq (h*u) + tested ζ P R := by
  intro P h u X W H w₀ g R
  have small : r ≤ (M:ℝ)/4 := by
    linarith only [size, hr, le_mul_of_one_le_left (zero_le_one.trans hr) hb]
  have large : r ≤ (L:ℝ)/4 :=
    small.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by norm_num))
  have sub (f g : Index D → ℝ) :
      tested ζ P (fun j => f j - g j) = tested ζ P f - tested ζ P g := by
    simp only [tested, mul_sub, sum_sub_distrib]
  have rem : tested ζ P R = A * (tested ζ P (p.remainderForce a U x top n r z.1) -
      tested ζ P (q.remainderForce a U x top n r z.2)) := by
    rw [← sub]
    unfold R tested
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have mass : tested ζ P (p.value z.1) - tested ζ P (q.value z.2) = normSq (h*u) := by
    rw [← sub]
    unfold tested normSq
    refine sum_congr rfl fun j _ => ?_
    simp only [p.value_eq, q.value_eq]
    change h j ^ 2 * (u j * u j) = (h j * u j)^2
    ring
  -- Subtract the extended discrepancy so the two fields agree on D.
  have common :
      fderiv ℝ (Mod.nearEnergy a U x r (Mod.shortLevels a L r)) (X-W) (p.testField ζ P) =
      fderiv ℝ (Mod.nearEnergy a U x r (Mod.shortLevels a M r)) ((Mod.pack M).symm z.2)
        (q.testField ζ P) := by
    rw [Mod.same_levels hb size le]
    refine common_smooth p q v.margin v.reg.choose_spec hb hr (fun _ hk => (mem_filter.mp hk).2)
      safe (p.supported_test ζ W) (q.supported_test ζ (q.extend P)) ?_ ?_
    · intro i hi
      simp only [Pi.sub_apply, W, p.extend_on P hi, P, difference, X, sub_sub_cancel]
    intro i hi
    simp only [Frame.testField, Pi.smul_apply', p.read ζ i hi, q.read ζ i hi,
      p.extend_on P hi, q.extend_on P hi]
  have drive := Mod.short_drive v.margin v.reg.choose_spec r X (X-W) (p.testField ζ P)
  rw [sub_sub_cancel, common] at drive
  unfold g H w₀
  rw [sub, p.test_split v top n large, q.test_split w top n small, drive, rem, ← mass,
    Real.sq_sqrt (by positivity)]
  ring

end Orient.Vib.Block
