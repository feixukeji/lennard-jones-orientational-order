import Order.GuardRead

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l c t T : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {s : G.Sites} {d : ℕ}

def traceAllowance (c : ℝ) := 1+112*pointConstant/c

lemma motion_trace (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    (hc : 0 < c) (ht : 0 < t)
    (E : InputVec b ≃ₗ[ℝ] Vec d) (basis : ∀ z, ‖E z‖^2 = G.physicalCost (G.toFrames θ) c t z)
    (hT : 0 ≤ T) (deep : 12*(listWidth T:ℝ) ≤ G.distance s) :
    (∑ σ, G.motionSize θ T s (signDir E σ)) ≤
      (Fintype.card (Signs d):ℝ)*(traceAllowance c*(1+8*T)*G.patchBill θ s (listWidth T)) := by
  choose pick mem eq using fun σ : Signs d =>
    exists_mem_eq_sup' (insert_nonempty (0:Lattice) (offsets T))
      (fun v => ‖G.shiftRead θ s (signDir E σ) v‖^2)
  have tr := G.angle_trace hl low hq tc buf ok card pin fixed θ hc ht E basis hT deep pick mem
  unfold motionSize
  simp_rw [eq,shiftRead]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine (add_le_add le_rfl tr).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have nn := G.patchBill_nn θ s (listWidth T)
  have := pointConstant_pos
  refine (add_le_add (le_mul_of_one_le_left nn (by linarith only [hT] : 1 ≤ 1+8*T))
    (mul_le_mul_of_nonneg_right (by linarith only [hT] : 7*(1+4*T) ≤ 7*(1+8*T))
      (by positivity : 0 ≤ 16*pointConstant*G.patchBill θ s (listWidth T)/c))).trans_eq ?_
  unfold traceAllowance
  ring

end Orient.Vib.Pinned.Net
