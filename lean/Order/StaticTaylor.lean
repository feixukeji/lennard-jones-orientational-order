import Order.LineRemainder
import Order.SmallOffset
import Order.StaticDerivative

/-! Taylor's inequality for a physical offset list. For large deviations
the segment need not stay separated. In that case the two value bounds
and the first variation suffice. -/
noncomputable section
open LJ hiding phi
open Real Finset
open scoped RealInnerProductSpace
namespace Orient.Vib
open Concrete

theorem static_taylor {η B : ℝ} (he : 0 < η) (hb : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ {L δ : ℝ} {U : Correction}, Regular η L U →
      PlaneNorm η U δ → 0 ≤ δ → ∀ (l : ℝ), 2*η < l → ∀ (k : ℕ) (z : Patch),
      let V := offsets (B*2^k)
      z 0 = 0 → Apart η z (insert 0 V) → ∀ D ≥ (0:ℝ), (∀ i ∈ V, ‖z i-triPoint l i‖ ≤ D) →
      |phi U V k z - phi U V k (triPoint l) -
        (∑ i ∈ V, ⟪staticCoeff U l k V i,z i-triPoint l i⟫)| ≤ C*δ*(1/16:ℝ)^k*D^2 := by
  obtain ⟨K,hk,line⟩ := Mod.phi_line he hb
  let H := 1+2*(4/η)^2+4/η
  have big : 1 ≤ H := by unfold H; linarith [sq_nonneg (4/η),show 0 < 4/η by positivity]
  refine ⟨H*K,one_le_mul_of_one_le_of_one_le big hk,?_⟩
  intro L δ U reg norm hd l gap k z V hz sep D dp bd
  let v : Patch := z-triPoint l
  let F := fun t : ℝ => phi U V k (triPoint l+t • v)
  let P := K*δ*(1/16:ℝ)^k
  have pp : 0 ≤ P := by have := zero_lt_one.trans_le hk; unfold P; positivity
  have hl : η < l := by linarith
  have v0 : v 0 = 0 := by simp [v,hz,triPoint_zero]
  have nz : 0 ∉ V := by simp [V,offsets_iff]
  have no (i) (m : i ∈ V) : ‖v i‖ ≤ D := bd i m
  have a : F 0 = phi U V k (triPoint l) := by simp [F]
  have b : F 1 = phi U V k z := by simp [F,v]
  change |phi U V k z - phi U V k (triPoint l) -
    (∑ i ∈ V, ⟪staticCoeff U l k V i,v i⟫)| ≤ _
  rw [static_total reg he.le hl nz,← a,← b]
  change |F 1 - F 0 - deriv F 0| ≤ _
  rw [show H*K*δ*(1/16:ℝ)^k = H*P by unfold P; ring]
  rcases le_or_gt D (η/4) with small|large
  · refine le_trans (b := P*D^2) (Mod.line_remainder ?_)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left pp big) (sq_nonneg _))
    intro t ht
    let y := triPoint l + t • v
    have y0 : y 0 = 0 := by simp [y,v0,triPoint_zero]
    have ay : Apart η y (insert 0 V) := Mod.small_offset he gap ht small v0 dp no
    obtain ⟨d,e,jet,_,_,e₂⟩ := line reg norm hd k y v D y0 v0 ay dp no
    exact ⟨d,e,jet.congr (.of_forall fun s => by simp only [F,y,V,add_smul,add_assoc]),e₂⟩
  obtain ⟨_,_,_,val,_,_⟩ := line reg norm hd k z v D hz v0 sep dp no
  obtain ⟨d,_,jet,val',first,_⟩ :=
    line reg norm hd k (triPoint l) v D (triPoint_zero _) v0 (tri_apart hl _) dp no
  exact Mod.coarse_offset he pp large (by rw [b]; exact val) (by rw [a]; exact val')
    ((congrArg abs (show deriv F 0 = d from jet.first.deriv)).trans_le first)

end Orient.Vib
