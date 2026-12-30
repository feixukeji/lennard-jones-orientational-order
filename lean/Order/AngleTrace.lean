import Order.PlaneSigns
import Order.SignedBasis

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l c t T : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {s : G.Sites} {d : ℕ}

lemma angle_trace (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    (hc : 0 < c) (ht : 0 < t)
    (E : InputVec b ≃ₗ[ℝ] Vec d) (basis : ∀ z, ‖E z‖^2 = G.physicalCost (G.toFrames θ) c t z)
    (hT : 0 ≤ T) (deep : 12*(listWidth T:ℝ) ≤ G.distance s)
    (pick : Signs d → Lattice) (mem : ∀ σ, pick σ ∈ insert 0 (offsets T)) :
    (∑ σ, ‖G.misalignment θ s (pick σ) (signDir E σ)‖^2) ≤
      (Fintype.card (Signs d):ℝ)*(7*(1+4*T)*(16*pointConstant*G.patchBill θ s (listWidth T)/c)) := by
  let S := insert 0 (offsets T)
  let K := 16*pointConstant*G.patchBill θ s (listWidth T)/c
  have nn : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) pointConstant_pos.le)
    (G.patchBill_nn ..)) hc.le
  have sub : S ⊆ ball (listWidth T) := fun _ hv => Rec.Fibre.in_ball.mpr (list_distance hv)
  have count : (S.card:ℝ) ≤ (1+4*T)^2 := by
    refine ((Nat.cast_le.mpr (card_le_card sub)).trans (ball_card _)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith only [width_le hT, hT]) 2
  have dual (v) (hv : v ∈ S) (z : InputVec b) :
      ‖G.tiltMap θ s v z‖^2 ≤ K*‖E z‖^2 := by
    rw [G.tiltMap_apply, basis, physicalCost, mul_add]
    refine (G.angle_point hl low hq tc buf ok card pin fixed θ true z deep
      (list_distance hv)).trans ?_
    rw [← mul_assoc K, show K*(c/2) = 8*pointConstant*G.patchBill θ s (listWidth T) by
      unfold K; field_simp; ring]
    exact le_add_of_nonneg_right (by positivity)
  simpa only [G.tiltMap_apply] using
    sign_max E S (G.tiltMap θ s) nn dual pick mem (by positivity : 0 ≤ 1+4*T) count

end Orient.Vib.Pinned.Net
