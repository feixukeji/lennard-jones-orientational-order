import Orient.Select
import Orient.Average
import Orient.Rotation

/-! §§9.3–9.4. Both limits are recomputed in the selected state. -/
open Filter Topology MeasureTheory LJ LJ.Local LJ.Exp
noncomputable section
namespace Orient

variable {m n β μ ℓ q ρ K : ℝ} {P : Measure Config}

private lemma pair_bound (hρ : 0 < ρ) {δ H D : ℝ} (hδ : 0 < δ)
    (hd : ρ ≤ D) (hh : 0 ≤ H) (hu : H ≤ D) (hl : D - H ≤ 2*δ) :
    (1-4*δ/ρ)*D^2 ≤ H^2 := by
  have hD := hρ.trans_le hd
  have h : D^2 - H^2 ≤ 4*δ*D := by
    nlinarith [mul_le_mul hl (show D + H ≤ 2*D by linarith) (by positivity) (by positivity)]
  have h' : 4*δ*D ≤ 4*δ/ρ*D^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*δ*D by positivity)]
  linarith

private lemma selected_order (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hρ : 0 < ρ)
    (hk : 0 < K) (hbig : 8*K/ρ ≤ β) (hP : Exp.IsGibbs m n β μ P)
    (hd : ∀ Q, Exp.IsGibbs m n β μ Q → ρ ≤ ∫ S, N 0 S ∂Q)
    {z : ℂ} (ha : ∀ᵐ S ∂P, P[N 0 | tail] S - ‖P[h ℓ q 0 | tail] S‖ ≤ 2*(K/β) ∧
      ‖P[h ℓ q 0 | tail] S - z‖ ≤ K/β) : Order ℓ q β (4*K/ρ) (ρ^2) P := by
  have := hP.prob
  let D := P[N 0 | tail]
  let H := P[h ℓ q 0 | tail]
  have hl := density_tail hn hm hb hP hd
  have hu := mark_tail hn hm hb hP ℓ q
  have dn := N_lp hn hm hb hP
  have gh := h_lp hn hm hb hP ℓ q
  have id : MemLp D 2 P := dn.condExp one_le_two
  have ih : MemLp H 2 P := gh.condExp one_le_two
  have iD := (memLp_two_iff_integrable_sq_norm id.aestronglyMeasurable).mp id
  have iH := (memLp_two_iff_integrable_sq_norm ih.aestronglyMeasurable).mp ih
  have low : ρ^2 ≤ ∫ S, ‖D S‖^2 ∂P := by
    have hle := integral_mono_ae (integrable_const (μ := P) (ρ^2)) iD
      (hl.mono fun S h => pow_le_pow_left₀ hρ.le (h.trans (le_abs_self _)) 2)
    simpa using hle
  have dpos := (show 0 < ρ^2 by positivity).trans_le low
  have eq : 4*K/ρ/β = 4*(K/β)/ρ := by ring
  have hmean := one_point (id.integrable one_le_two) (ih.integrable one_le_two) ha
  unfold D H at hmean
  rw [integral_condExp tail_le, integral_condExp tail_le] at hmean
  have hd₀ := hd P hP
  have hp := hρ.trans_le hd₀
  refine ⟨⟨∫ S, ‖H S‖^2 ∂P, ∫ S, ‖D S‖^2 ∂P, ?_, ?_, low, ?_, ?_⟩,
    hp, ?_, broken_of_mean (ℓ := ℓ) (q := q) (gibbsStationary _ _ _ _ hn hm hb _ hP)
      (dn.integrable one_le_two) ?_⟩
  · simpa only [H,tr_tr,h, tr_zero, RCLike.ofReal_eq_complex_ofReal] using
      (corr_limit hn hm hb hP gh (h_meas ℓ q) (h_local ℓ q))
  · simpa [D,N,tr_zero] using (corr_limit hn hm hb hP dn N_meas N_local)
  · rw [le_div_iff₀ dpos,eq,← integral_const_mul]
    refine integral_mono_ae (iD.const_mul _) iH ?_
    filter_upwards [hl,hu,ha] with S h₁ h₂ h₃
    change _ * ‖D S‖^2 ≤ _
    rw [Real.norm_of_nonneg (hρ.le.trans h₁)]
    exact pair_bound hρ (by positivity) h₁ (norm_nonneg _) h₂ h₃.1
  · rw [div_le_iff₀ dpos,one_mul]
    exact integral_mono_ae iH iD (hu.mono fun S h =>
      pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_abs_self _)) 2)
  · rw [le_div_iff₀ hp,eq]
    have he : 4*(K/β)/ρ*ρ = 4*(K/β) := div_mul_cancel₀ _ hρ.ne'
    linarith [mul_le_mul_of_nonneg_left hd₀ (show 0 ≤ 4*(K/β)/ρ by positivity)]
  · have hle : 8 * (K/β) ≤ ρ := by
      rw [← mul_div_assoc, div_le_iff₀ hb, mul_comm ρ]
      exact (div_le_iff₀ hρ).mp hbig
    linarith

theorem tailStep : TailStep := by
  intro m n β μ ℓ q ρ K hn hm hb hρ hk hbig input
  obtain ⟨P,hP,hbox⟩ := input.squares
  have := hP.prob
  have dn := N_lp hn hm hb hP
  have gh := h_lp hn hm hb hP ℓ q
  have hcost : (∫ S, P[N 0 | tail] S ∂P) - (∫ S, ‖P[h ℓ q 0 | tail] S‖ ∂P) ≤ K/β := by
    rw [integral_condExp tail_le]
    by_contra! h
    obtain ⟨s,hs,hc⟩ := avg_close hn hm hb hP gh (h_meas _ _) (h_local _ _)
      (half_pos (sub_pos.mpr h))
    linarith [hbox s hs]
  obtain ⟨A,z,hA,hpos,ha⟩ := select_ball stronglyMeasurable_condExp.measurable
    stronglyMeasurable_condExp.measurable integrable_condExp integrable_condExp
    (div_pos hk hb) hcost
  have hQ := tail_gibbs hP hA hpos
  refine ⟨_,hQ,gibbsStationary _ _ _ _ hn hm hb _ hQ,
    selected_order hn hm hb hρ hk hbig hQ input.dense (z := z) ?_⟩
  filter_upwards [ProbabilityTheory.ae_cond_mem (μ := P) (tail_le A hA),
    tail_condExp hA hpos (dn.integrable one_le_two),
    tail_condExp hA hpos (gh.integrable one_le_two)] with S hs hd hh
  rw [hd,hh]
  exact ha S hs

end Orient
