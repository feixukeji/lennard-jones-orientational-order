import Order.PixelBasis

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete

lemma pixel_count {M j : ℕ} (hj : j ≤ rootLevel M) :
    ((pixels M j).card:ℝ) = 2*((16:ℝ)^j)^2 := by
  have part := Block.partition (scale_pos M j) (scale_div M j)
  have size : blockSize M j * 16^j = patchSize M := by
    rw [blockSize,patchSize,← pow_add,Nat.sub_add_cancel hj]
  have area (D) (hD : D ∈ tiles (patchSize M) (blockSize M j)) :
      (id D).card = (blockSize M j)^2 := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hD
    exact cell_card _ _
  have count : (tiles (patchSize M) (blockSize M j)).card = (16^j)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (scale_pos M j).ne')
    rw [← mul_pow,mul_comm (16^j),size,← square_card (patchSize M),← part.1,
      card_biUnion part.2.1,sum_congr rfl area,sum_const,smul_eq_mul]
  rw [pixels,card_product,card_univ,Fintype.card_fin,count,mul_comm]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

lemma pixel_prices {M : ℕ} {B H : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H) :
    (∑ j ∈ range (rootLevel M+1), (pixelWeight M j*B +
      (pixels M j).card*(H*pixelRate M j)/pixelWeight M j)) ≤
      4*(patchSize M:ℝ)^2*B+8*H := by
  let N := (patchSize M:ℝ)
  have pos : 0 < N := Nat.cast_pos.mpr (size_pos M)
  let price (j : ℕ) := pixelWeight M j*B + (pixels M j).card*(H*pixelRate M j)/pixelWeight M j
  have base : price 0 = N^2*B+2*H := by
    unfold price
    rw [pixel_count (Nat.zero_le _)]
    simp only [pixelWeight,pixelRate,↓reduceIte,pow_zero,one_pow,mul_one]
    change N^2*B+2*(H*N^2)/N^2 = _
    rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  have level (j) (hj : j ∈ range (rootLevel M)) :
      price (j+1) = (N*B+2*H/N)*(16:ℝ)^(j+1) := by
    unfold price
    rw [pixel_count (show j+1 ≤ rootLevel M from mem_range.mp hj)]
    simp only [pixelWeight,pixelRate,Nat.succ_ne_zero,↓reduceIte,mul_one]
    change N*16^(j+1)*B+2*((16:ℝ)^(j+1))^2*H/(N*16^(j+1)) = _
    field_simp
  have series : (∑ j ∈ range (rootLevel M), (16:ℝ)^(j+1)) ≤ 2*N := by
    simp_rw [pow_succ]
    rw [← sum_mul]
    have eq : (16:ℝ)^rootLevel M = N := by simp [N,patchSize]
    linarith only [geom_sum_mul (16:ℝ) (rootLevel M),eq,pos]
  have upper := mul_le_mul_of_nonneg_left series (by positivity : 0 ≤ N*B+2*H/N)
  rw [show (N*B+2*H/N)*(2*N) = 2*N^2*B+4*H by field_simp; ring] at upper
  change (∑ j ∈ range (rootLevel M+1), price j) ≤ 4*N^2*B+8*H
  rw [sum_range_succ',base,sum_congr rfl level,← mul_sum]
  linarith only [upper,mul_nonneg (sq_nonneg N) hb,hh]

end Orient.Vib.Block
