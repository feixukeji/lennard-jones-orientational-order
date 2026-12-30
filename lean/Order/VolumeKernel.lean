import Order.PinStep
import Order.PinIntegral

noncomputable section
open LJ Finset
namespace Orient.Thin.Cluster

def volumeKernel {ι : Type} [Fintype ι] [DecidableEq ι] (p : Period)
    (k : ℕ) (a : ι) (x : Plane) (y : ι → Plane) :=
  let K := kernel6 p y
  let W := forestSum K {a} (univ.erase a)
  pinSum K * reach p y x + (Fintype.card ι : ℝ) * k * (W * reach p y x) + W

lemma volumeKernel_nn {ι : Type} [Fintype ι] [DecidableEq ι] (p : Period)
    (k : ℕ) (a : ι) (x : Plane) (y : ι → Plane) : 0 ≤ volumeKernel p k a x y := by
  let _ : Nonempty ι := ⟨a⟩
  have hk (i j) : 0 ≤ kernel6 p y i j := (K6_pos _ _ _).le
  have h := pinSum_nonneg hk
  have h' := forest_nonneg hk {a} (univ.erase a)
  have h'' := reach_pos p y x
  unfold volumeKernel
  dsimp only
  positivity

end Orient.Thin.Cluster
