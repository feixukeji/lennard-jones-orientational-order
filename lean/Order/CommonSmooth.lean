import Order.ShortForce
import Order.LocalEnergy
import Order.FrameSize
import Order.ReadInterior

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol

theorem common_smooth {D : Finset Lattice} {M N : ℕ} {x r L : ℝ} {S : Finset ℕ}
    {a : Params} {U : Correction} {ζ : Lattice → ℝ} (p : Frame D M) (q : Frame D N)
    (m : Margin a x) (reg : Regular a.η L U) (hb : 1 ≤ listRadius a) (hr : 1 ≤ r)
    (short : ∀ k ∈ S, (2:ℝ)^k < r) (safe : Protected D (4*listRadius a*r) ζ)
    {Y T : Field M} {Z V : Field N} (ht : p.Supported ζ T) (hv : q.Supported ζ V)
    (y : ∀ v ∈ D, Y (p.atSite v) = Z (q.atSite v))
    (t : ∀ v ∈ D, T (p.atSite v) = V (q.atSite v)) :
    fderiv ℝ (Mod.nearEnergy a U x r S) Y T =
      fderiv ℝ (Mod.nearEnergy a U x r S) Z V := by
  let rel (P : Patch) : Patch := fun b => P b - P 0
  let F (P : Patch) := (∑ b ∈ offsets r, pair a (triPoint x b) (rel P b))/2 +
    ∑ k ∈ S, remainder a U x k (rel P)
  have decomp {K : ℕ} (W : Field K) :
      Mod.nearEnergy a U x r S W = ∑ i, F (periodic W i) := by
    have center (i : Sites K) : rel (periodic W i) = relative i W := by
      funext b
      simp only [rel, at_zero, relative]
    simp only [Mod.nearEnergy, Mod.pairs, Mod.partialLists, Mod.item, F, center, sum_add_distrib]
    rw [add_right_inj, sum_comm]
  have reads : Reads (4*listRadius a*r) F := by
    intro P Q agree
    have hp := zero_le_one.trans hb
    have rp := zero_le_one.trans hr
    have zero : P 0 = Q 0 := agree 0 (by
      simp only [distance, sub_self, abs_zero, max_self]
      positivity)
    have same (b) (h : distance 0 b ≤ 4*listRadius a*r) : rel P b = rel Q b := by
      simp only [rel, agree b h, zero]
    unfold F
    refine congrArg₂ (· + ·) (congrArg (· / 2) (sum_congr rfl ?_)) (sum_congr rfl ?_)
    · intro b h
      refine congrArg (pair a (triPoint x b)) (same b ((offset_distance b).trans ?_))
      exact mul_le_mul (by linarith only [hb]) ((offsets_iff _ _).mp h).2
        (norm_nonneg _) (by positivity)
    · intro k hk
      refine Mod.remainder_agree a U x k fun b h => same b ((list_distance hp h).trans ?_)
      exact mul_le_mul (by linarith only [hp]) (short k hk).le (by positivity) (by positivity)
  have variation {K : ℕ} (W B : Field K) :
      HasDerivAt (fun s : ℝ => (∑ i, F (periodic (W+s • B) i)) - ∑ i, F (periodic W i))
        (fderiv ℝ (Mod.nearEnergy a U x r S) W B) 0 := by
    simp only [← decomp]
    have sm := Mod.near_smooth (M := K) (r := r) (S := S) m reg
    exact (Mod.Line.along (x := W) sm.contDiffAt B).first.sub_const _
  exact (variation Y T).unique ((variation Z V).congr_of_eventuallyEq
    (.of_forall (p.common_variation q reads safe ht hv y t)))

end Orient.Vib.Block
