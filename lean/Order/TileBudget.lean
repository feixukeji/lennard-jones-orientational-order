import Order.ChartDiscrepancy
import Order.WideRoom

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

lemma tile_budget {b : Record} {p : Period} {y : b.Space} {l q B : ℝ}
    {G : Net b p y l q} {s : G.Sites} {k L N : ℕ} {i : Vib.Sites L}
    {J : Plan (b.free*2) (Mod.dim L)} (short : N ≤ 16^k)
    (budget : Budget J (fun z =>
      Swap.Str.gradient (Block.square (Block.patchSize (wideSide k))) (G.patchGap s i z)) B) :
    let Δ := fun w z => localGap (G.patchGap s i z) (inset k+w) N
    (∀ w ∈ Block.square (16^k), Integrable (Δ w) J) ∧
      (∑ w ∈ Block.square (16^k), ∫ z, Δ w z ∂J) ≤ 40000*(1+(N:ℝ))^3*B := by
  intro Δ
  let S := Block.square (16^k)
  have pay := budget.mul (by positivity : 0 ≤ 40000*(1+(N:ℝ))^3)
  have bound (z) := localGap_total (G.patchGap s i z) short
  have nn (w z) : 0 ≤ Δ w z := localGap_nn ..
  have int (w) (hw : w ∈ S) : Integrable (Δ w) J :=
    pay.1.mono_nonneg (G.gap_continuous s i _ _).aestronglyMeasurable
      (.of_forall (nn w)) (.of_forall fun z => (single_le_sum
        (f := fun u => Δ u z) (fun _ _ => nn _ _) hw).trans (bound z))
  refine ⟨int,?_⟩
  rw [← integral_finsetSum S int]
  exact (integral_mono (integrable_finsetSum S int) pay.1 bound).trans pay.2

def tileCharge (B : ℝ) (N : ℕ) := (N+4:ℝ)^2+40000*5^3*B

lemma tileCharge_pos {B : ℝ} (h : 0 ≤ B) (N : ℕ) : 0 < tileCharge B N := by
  unfold tileCharge
  positivity

lemma small_tile_cost {T B : ℝ} {d k N : ℕ} (ht : 1 ≤ T) (hb : 0 ≤ B)
    (len : (d:ℝ) ≤ 4*T) (small : 16^k ≤ N ∨ 16^k ≤ d) :
    ((16:ℝ)^k)^2*T ≤ tileCharge B N*T^3 := by
  have tp := zero_lt_one.trans_le ht
  have size : (16:ℝ)^k ≤ (N+4:ℝ)*T := by
    rcases small with h|h
    · have up : (16:ℝ)^k ≤ N := by exact_mod_cast h
      linarith only [up,le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) ht,ht]
    have up : (16:ℝ)^k ≤ d := by exact_mod_cast h
    linarith only [up,len,show 0 ≤ (N:ℝ)*T by positivity]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) size 2) tp.le).trans ?_
  rw [mul_pow, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma large_tile_cost {T B : ℝ} {d : ℕ} (ht : 1 ≤ T) (hb : 0 ≤ B)
    (len : (d:ℝ) ≤ 4*T) (N : ℕ) :
    40000*(1+(d:ℝ))^3*B ≤ tileCharge B N*T^3 := by
  have up : 1+(d:ℝ) ≤ 5*T := by linarith only [len,ht]
  have h := pow_le_pow_left₀ (by positivity) up 3
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 40000)) hb).trans ?_
  have := zero_lt_one.trans_le ht
  unfold tileCharge
  linarith only [show 0 ≤ (N+4:ℝ)^2*T^3 by positivity]

end Orient.Vib.Pinned.Net
