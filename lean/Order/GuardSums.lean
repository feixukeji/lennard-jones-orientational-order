import Order.ListScore
import Order.MotionMoment
import Order.MotionTrace

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def motionTotal (θ : G.Angles) (B : ℝ) (n : ℕ) (z : InputVec b) :=
  ∑ k ∈ range n, (4/63:ℝ)^k * ∑ s ∈ G.core B k, G.motionSize θ (B*2^k) s z

lemma motionTotal_nn (θ : G.Angles) (B : ℝ) (n : ℕ) (z : InputVec b) :
    0 ≤ G.motionTotal θ B n z :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => G.motionSize_nn ..)

def patchMax (T : ℝ) (X : Patch) :=
  (insert 0 (offsets T)).sup' (insert_nonempty _ _) (fun v => ‖X v‖)

lemma patchMax_nn (T : ℝ) (X : Patch) : 0 ≤ patchMax T X :=
  (norm_nonneg (X 0)).trans (le_sup' (fun i => ‖X i‖) (mem_insert_self ..))

lemma patchMax_le (T : ℝ) (X : Patch) : ∀ i ∈ insert 0 (offsets T), ‖X i‖ ≤ patchMax T X :=
  fun _ hi => le_sup' (fun i => ‖X i‖) hi

def readTotal (phys : Bool) (B : ℝ) (n : ℕ) (v : b.Space) :=
  ∑ k ∈ range n, (4/63:ℝ)^k *
    ∑ s ∈ G.core B k, patchMax (B*2^k) (G.diff phys v s)^2

def totalScore (a : Params) (U : Correction) (θ : G.Angles) (n : ℕ) (x : InputVec b) :
    InputVec b →L[ℝ] ℝ :=
  ∑ k ∈ range n, ∑ s ∈ G.core (listRadius a) k, G.listScore a U θ k s x

def changeTotal (a : Params) (U : Correction) (θ : G.Angles) (n : ℕ) (x : InputVec b) :=
  ∑ k ∈ range n, ∑ s ∈ G.core (listRadius a) k, G.changeList a U θ k s x

def driftTotal (a : Params) (U : Correction) (θ : G.Angles) (n : ℕ) (x : InputVec b) :=
  ∑ k ∈ range n, ∑ s ∈ G.core (listRadius a) k, G.driftList a U θ k s x

lemma joint_sum_sq {ι κ : Type} (I : Finset ι) (J : ι → Finset κ)
    (f g h : ι → κ → ℝ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (nn : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ g i j)
    (bound : ∀ i ∈ I, ∀ j ∈ J i, |f i j| ≤ w i * √(g i j) * h i j) :
    (∑ i ∈ I, ∑ j ∈ J i, f i j)^2 ≤
      (∑ i ∈ I, w i * ∑ j ∈ J i, g i j) * (∑ i ∈ I, w i * ∑ j ∈ J i, h i j^2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i hi => mul_nonneg (hw i hi) (sum_nonneg (nn i hi)))
    (fun i hi => mul_nonneg (hw i hi) (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  intro i hi
  rw [mul_sum,mul_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul (J i)
    (fun j hj => mul_nonneg (hw i hi) (nn i hi j hj))
    (fun _ _ => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro j hj
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (bound _ hi _ hj) 2).trans_eq ?_
  rw [mul_pow,mul_pow,sq_sqrt (nn _ hi _ hj)]
  ring

end Orient.Vib.Pinned.Net
