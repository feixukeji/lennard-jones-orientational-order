import Order.BlockWindow

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol

theorem offset_patch {M k : ℕ} {B : ℝ} (hb : 1 ≤ B) (hm : 8*B*2^k ≤ M)
    (i : Sites M) (v : Lattice) (m : v ∈ insert 0 (offsets (B*2^k))) :
    let p := Nat.clog 2 ⌈3*B⌉₊ + k
    2^p ≤ M ∧ ∃ j : Sites M, ∃ u ∈ square (2^p), ∃ w ∈ square (2^p),
      ∀ z : Field M, relative i z v = periodic z j u - periodic z j w := by
  intro p
  let N := ⌈3*B⌉₊
  have bp := zero_lt_one.trans_le hb
  have lo : 3*B ≤ (N : ℝ) := Nat.le_ceil _
  have hn : 1 < N := by exact_mod_cast (show (1:ℝ) < N by linarith)
  have scale : (2:ℝ)^p = 2^(Nat.clog 2 N) * 2^k := pow_add _ _ _
  constructor
  · have prev : (2:ℕ)^(Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self (by decide) hn
    have top := Nat.mul_le_mul_left 2 prev.le
    rw [← pow_succ', Nat.sub_add_cancel (Nat.clog_pos (by decide : 1 < 2) hn)] at top
    have upper : (2:ℝ)^Nat.clog 2 N ≤ 8*B := by
      have c : (N:ℝ) < 3*B + 1 := Nat.ceil_lt_add_one (by positivity)
      have d : (2:ℝ)^Nat.clog 2 N ≤ 2*N := by exact_mod_cast top
      linarith only [hb, c, d]
    exact_mod_cast scale.trans_le ((mul_le_mul_of_nonneg_right upper (by positivity)).trans hm)
  let R := ⌈2*(B*2^k)⌉₊
  have room : R < 2^p := by
    have lower : 3*B ≤ (2:ℝ)^Nat.clog 2 N :=
      lo.trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N)
    have c : (R:ℝ) < 2*(B*2^k) + 1 := Nat.ceil_lt_add_one (by positivity)
    have gap : 1 ≤ B*2^k := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (by norm_num))
    have d := mul_le_mul_of_nonneg_right lower (by positivity : 0 ≤ (2:ℝ)^k)
    exact_mod_cast (show (R:ℝ) < 2^p by linarith only [c, gap, d, scale])
  have box : v ∈ Concrete.box R := by
    rcases mem_insert.mp m with rfl | hv
    · simp [Concrete.box]
    exact mem_of_mem_erase (mem_filter.mp hv).1
  simp only [Concrete.box, mem_product, mem_Icc] at box
  let u : Lattice := (max v.1 0, max v.2 0)
  let w : Lattice := (max (-v.1) 0, max (-v.2) 0)
  have mem : u ∈ square (2^p) ∧ w ∈ square (2^p) := by
    simp only [u, w, square, mem_product, mem_Ico]
    omega
  have diff : -w + u = v := by
    apply Prod.ext <;> simp only [w, u, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;>
      omega
  have pos := Nat.zero_lt_of_lt i.1.isLt
  refine ⟨translation pos (-w) i, u, mem.1, w, mem.2, fun z => ?_⟩
  have shift (r : Lattice) : periodic z (translation pos (-w) i) r = periodic z i (-w + r) :=
    (periodic_comp z i (-w) r).symm
  rw [shift, shift, diff, neg_add_cancel, at_zero, relative]

end Orient.Vib.Block
