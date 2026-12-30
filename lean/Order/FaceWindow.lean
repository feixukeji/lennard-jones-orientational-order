import Order.SquareLoss
import Orient.Vib.Mod.Paths

noncomputable section
open LJ hiding box
open Real Finset
namespace Orient.Rec.Fibre.Mesh
open Concrete

def origin (n : ℕ) : Lattice := (-(n:ℤ),-(n:ℤ))

def faceSum (n : ℕ) (P : Patch) (f : Rigid.Op → ℝ) :=
  sumFaces (2*n+1) (window P (origin n)) f

lemma face_nn (n : ℕ) (P : Patch) (B : Rigid.Op) : 0 ≤ faceSum n P (loss B) :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma face_mono {n m : ℕ} (le : n ≤ m) (P : Patch) (B : Rigid.Op) :
    faceSum n P (loss B) ≤ faceSum m P (loss B) :=
  window_loss (a := origin n) (c := origin m) (s := 2*n+1) (n := 2*m+1)
    (by simp only [fitsSquare,origin]; omega) P B

lemma face_zero (n : ℕ) (P : Patch) (B : Rigid.Op) :
    ‖face P 0 - B‖^2 ≤ faceSum n P (loss B) := by
  apply le_trans _ (face_mono (Nat.zero_le n) _ _)
  simp [faceSum,sumFaces,origin,square,lo,loss,face_window]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma compare_axes (n : ℕ) (P : Patch) (B C : Rigid.Op) :
    (n:ℝ)^2*‖B-C‖^2 ≤ 2*faceSum n P (loss B)+2*faceSum n P (loss C) := by
  have size : (n:ℝ)^2 ≤ ((square (2*n+1)).card:ℝ) := by
    rw [card_square]; exact_mod_cast Nat.pow_le_pow_left (show n ≤ 2*n+1 by omega) 2
  refine (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans ?_
  unfold faceSum sumFaces
  rw [mul_sum,mul_sum,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a _
  dsimp only [loss]
  generalize face _ _ = F
  generalize reverseFace _ _ = G
  have b := norm_sub_le_norm_sub_add_norm_sub B F C
  rw [norm_sub_rev B F] at b
  linarith only [pow_le_pow_left₀ (norm_nonneg _) b 2,sq_nonneg (‖F-B‖-‖F-C‖),
    sq_nonneg ‖G-B‖,sq_nonneg ‖G-C‖]

end Orient.Rec.Fibre.Mesh
