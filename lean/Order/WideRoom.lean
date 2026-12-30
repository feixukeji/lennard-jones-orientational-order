import Order.OffsetFibre

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

def comparisonDepth (w : Window) (u : ℝ) := 50000+16*depthFactor w u

lemma comparisonDepth_large (w : Window) {u : ℝ} (hu : 0 ≤ u) :
    50000 ≤ comparisonDepth w u := by
  unfold comparisonDepth
  linarith only [hu, (depthFactor_large w hu).1]

lemma wide_room {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    {G : Net b p y l q} {s : G.Sites} {w : Window} {u : ℝ} {k M n : ℕ}
    (hl : 0 < l) (low : baseLength w ≤ l) (hp : p.L = M*l) (width : p.L ≤ 16*2^n)
    (pin : b.K.Nonempty) (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (hu : 0 ≤ u) (hs : s ∈ G.fringe (comparisonDepth w u) k) (hk : k ≠ 0) :
    (150+u)*wideSide k ≤ G.distance (G.originAt k s) ∧
    wideSide k ≤ M ∧ (wideSide k:ℝ) ≤ 2^n ∧ (wideSide k:ℝ) ≤ 2^n/(2*l) := by
  have gap := (abs_le.mp (G.distance_gap hl pin (G.originAt k s) (inset k))).2
  rw [show move G.frame (inset k) (G.originAt k s) = s from Equiv.apply_symm_apply ..] at gap
  have len : (hex (inset k):ℝ) ≤ 12*16^k := by exact_mod_cast inset_size k
  have deep := ((G.fringe_iff _ _ _).mp hs).2.1.resolve_left hk
  unfold comparisonDepth at deep
  have span : (wideSide k:ℝ) = 256*16^k := by rw [wide_side]; push_cast; rfl
  have room (x : ℝ) (hx : 16*x ≤ depthFactor w u) :
      x*wideSide k ≤ G.distance (G.originAt k s) := by
    rw [span]
    have nn : (0:ℝ) ≤ 16^k := by positivity
    linarith only [gap, len, deep, nn, mul_le_mul_of_nonneg_right hx nn]
  obtain ⟨a, bnd⟩ := depthFactor_large w hu
  have level := room _ a
  have upper : G.distance (G.originAt k s) ≤ 2*M := (depth_upper hl hp pin fixed _).2
  have nn := Nat.cast_nonneg (α := ℝ) (wideSide k)
  have step : 150*(wideSide k:ℝ) ≤ 2*M := by
    linarith only [level, upper, mul_nonneg hu nn]
  have small := (room _ bnd).trans upper
  rw [div_mul_eq_mul_div] at small
  have limit := (div_le_iff₀ (base_pos w)).mp small
  have period := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*(M:ℝ))
  refine ⟨level, ?_, ?_, ?_⟩
  · exact_mod_cast (show (wideSide k:ℝ) ≤ M by linarith only [step, nn])
  · linarith only [limit, period, hp, width, nn]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right step hl.le, hp, width, mul_nonneg nn hl.le]

end Orient.Vib.Pinned.Net
