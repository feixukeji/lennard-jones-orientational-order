import Orient.Swap.Cover
import Orient.Design.Calibration

/-! Uniform constants for the old positive support. -/
noncomputable section
open Set Filter Topology LJ LJ.Exp Orient.Concrete
namespace Orient.Swap

lemma edge_scale (w : Window) : ∀ᶠ a in table w,
    ∀ t ∈ Icc a.tlo a.thi, EdgeScale a (ell a.w.m a.w.n t) := by
  obtain ⟨K₀,hK⟩ := interval w
  let K := max 1 K₀
  have k : 0 < K := lt_max_of_lt_left one_pos
  have pos := (hK K (le_max_right _ _)).pos
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have ηp : 0 < η := hη
  intro L _ Ct _ ct _
  have hC := after (by decide : 23 < 26) (fun x => 2*x 13)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 13 ≠ j)])
  filter_upwards [hC,knobs_large (by decide : 13 < 26) 0,knobs_large (by decide : 18 < 26) 1,
    knobs_large (by decide : 7 < 26) 1,knobs_large (by decide : 8 < 26) (2000*K),
    knobs_large (by decide : 8 < 26) (8/η)] with x c g l h7 h8 hη'
  have p : 0 < x 7 := zero_lt_one.trans h7
  have p' : 0 < x 8 := by linarith
  have p₁ : 0 < x 18 := zero_lt_one.trans l
  refine .of_forall fun β t _ s hs => ?_
  have h := pos s hs
  have lp := pos_of_mul_pos_right (zero_lt_one.trans_le h) k.le
  refine ⟨show 0 < x 13*(x 18)⁻¹ by positivity,?_,
    show 0 < (x 8)⁻¹*(x 7)⁻¹ by positivity,le_min ?_ ?_⟩
  · change 2*(x 13*(x 18)⁻¹) ≤ x 23
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right g.le (inv_le_one_of_one_le₀ l.le))
      (by norm_num : (0:ℝ) ≤ 2)).trans c.le
  · change 2*((x 8)⁻¹*(x 7)⁻¹) ≤ η/4
    have h' := (div_lt_iff₀ ηp).mp hη'
    field_simp
    nlinarith
  change 2*((x 8)⁻¹*(x 7)⁻¹) ≤ ell w.m w.n s*(x 7)⁻¹/1000
  field_simp
  nlinarith

theorem cover_uniform : Uniform D fun r _ => ∀ j, r.Spaced j → ∀ p ν, Cover r j p ν := by
  intro w
  filter_upwards [edge_scale w] with a edge
  intro n v c U _ j sp p ν
  have b := (show Numeric a from n).base
  have hr : 4 ≤ a.R j := by
    have b' : 2 ≤ a.β := by
      have k : Numeric a := n
      linarith [k.big,k.cold]
    have h : 4 ≤ ⌈a.β^2⌉₊ := by
      exact_mod_cast (show (4:ℝ) ≤ ⌈a.β^2⌉₊ by nlinarith [Nat.le_ceil (a.β^2)])
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < a.B) j))
  exact cover v c hr (edge _ (sp.1 j le_rfl).1)

theorem localization_of_refill_ends
    (h : Charts → Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j →
      FreeEnergy r j → ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν →
      RefillDiscs r j p ν ∧ (0 < r.Zo j p ν →
        ∀ q : Period, r.reference j q → q.angle = r.fitAngle j p ν → Ends r j p q ν)) :
    Localization D := by
  apply localization_of_seams
  intro ch w
  filter_upwards [cover_uniform w,h ch w] with a cov he
  intro n v c U hu j hi sp g fe p hp ν ok
  obtain ⟨fill,ends⟩ := he n v c U hu j hi sp g fe p hp ν ok
  exact ⟨fill,fun h => ⟨cov n v c U hu j sp p ν,ends h⟩⟩

end Orient.Swap
