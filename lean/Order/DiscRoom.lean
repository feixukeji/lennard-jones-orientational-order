import Order.FaceWindow
import Order.RouteGeometry

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Rec.Fibre.Mesh
open Concrete Vib

theorem in_range {n N : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) (a : ℕ × ℕ)
    (ma : a ∈ square (2*n+1)) :
    (hex (origin n + lo a.1 a.2):ℝ) ≤ 3/5*(8*N) ∧
      (hex (origin n + hi a.1 a.2):ℝ) ≤ 3/5*(8*N) := by
  simp only [square, mem_product, mem_range] at ma
  have bounds : hex (origin n + lo a.1 a.2) ≤ 4*N ∧ hex (origin n + hi a.1 a.2) ≤ 4*N := by
    simp only [hex, rad, origin, lo, hi, Prod.fst_add, Prod.snd_add]
    omega
  have room : ((4*N:ℕ):ℝ) ≤ 3/5*(8*N) := by
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  exact ⟨(Nat.cast_le.mpr bounds.1).trans room, (Nat.cast_le.mpr bounds.2).trans room⟩

theorem point_hex (v : Lattice) : ‖pt v‖ ≤ (hex v:ℝ) := by
  obtain ⟨s, stop, bound⟩ := route_steps v
  simpa only [stop] using bound (hex v) le_rfl

theorem window_size {B : ℝ} (hb : 5 ≤ B) (k : ℕ) :
    let n := 2^(Nat.clog 2 ⌈2*B⌉₊+k)
    2*B*2^k ≤ (n:ℕ) ∧ ((n:ℕ):ℝ) ≤ 5*B*2^k := by
  intro n
  let N := ⌈2*B⌉₊
  have bp : 0 < B := by linarith
  have lo : 2*B ≤ (N:ℝ) := Nat.le_ceil _
  have hn : 1 < N := by exact_mod_cast (show (1:ℝ) < N by linarith)
  have scale : (n:ℝ) = (2:ℝ)^Nat.clog 2 N * 2^k := by
    unfold n N
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [scale]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact lo.trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have prev : (2:ℕ)^(Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self (by decide) hn
  have top := Nat.mul_le_mul_left 2 prev.le
  rw [← pow_succ', Nat.sub_add_cancel (Nat.clog_pos (by decide : 1 < 2) hn)] at top
  have upper : (2:ℝ)^Nat.clog 2 N ≤ 2*N := by exact_mod_cast top
  have ceil : (N:ℝ) < 2*B + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [upper, ceil, hb]

end Orient.Rec.Fibre.Mesh
