import Orient.Swap.Loc.Exit

/-! A single local comparison handles both a refill against the empty
interior and an incoming channel against its output. -/
noncomputable section
open LJ Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {i j : ℕ} {p : Period} {ν : Channel} {A B : Cloud}

def Admissible (a : Params) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  separated p a.η (ν.2.1 ∪ A) ∧ ∀ x ∈ A, x.1 ∈ polygon a j p ν

lemma refill_admissible (pos : 0 < (run a U).refill j p ν A) : Admissible a j p ν A := by
  obtain ⟨_,g⟩ := completion (l := (run a U).spacing) (o := false) (a := a)
    (j := j) (p := p) (ν := ν) (A := A) pos
  exact ⟨g.1,g.2.2.2.1⟩

lemma exit_channel (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (ok : (run a U).ChannelOK j p ν) (ij : i ≤ j)
    (old : ∃ D, 0 < (run a U).old j p ν D)
    (hA : Admissible a j p ν A) (hB : Admissible a j p ν B) :
    |(run a U).exitRate i p (ν.2.1 ∪ A) - (run a U).exitRate i p (ν.2.1 ∪ B)| ≤
      a.rateCost*a.κ*a.β*(a.R j:ℝ)^2/(a.R i:ℝ)^2 := by
  have hr := sc.1.trans (radius_ge n j)
  have rad := polygon_radius (l := (run a U).spacing) (p := p) (ν := ν)
    (Nat.cast_pos.mp (zero_lt_one.trans_le hr)) (zero_lt_one.trans_le (K_large a)) old
  have dom {D} (hd : Admissible a j p ν D) : ∀ x ∈ ν.2.1 ∪ D, x.1 ∈ p.domain := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (ok.2.2.1 _ h).1
    exact (hd.2 _ h).1
  exact exit_difference n v c s sc rate sp hp ok.1 ij hA.1 hB.1 (dom hA) (dom hB)
    (LocalChange.union _ (fun _ h => close_lift (rad _ (hA.2 _ h)))
      (fun _ h => close_lift (rad _ (hB.2 _ h))))

theorem prior_bound (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (ok : (run a U).ChannelOK j p ν)
    (old : ∃ D, 0 < (run a U).old j p ν D) (eq : (run a U).refill j p ν A = 1) :
    Prior (run a U) j p ν A := by
  intro i hi
  have empty : Admissible a j p ν ∅ := ⟨by rw [Finset.union_empty]; exact ok.2.1,by simp⟩
  have e := exit_channel n v c s sc rate sp hp ok hi.le old
    (refill_admissible (U := U) (zero_lt_one.trans_eq eq.symm)) empty
  rw [Finset.union_empty] at e
  have r : 0 ≤ a.rateCost := le_trans (by positivity) rate.1
  have κ : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have b := c.1
  have ij := sc.1.trans (radius_ge n i)
  have jr := sc.1.trans (radius_ge n j)
  refine (le_abs_self _).trans (e.trans ((div_le_self (by positivity) (one_le_pow₀ ij)).trans ?_))
  have u := (mul_le_of_le_one_right r rate.2.2).trans (rate.2.1.trans (radius_ge n j))
  calc
    _ ≤ (a.R j:ℝ)*a.R j*(a.R j:ℝ)^2 := by gcongr; exact radius_ge n j
    _ = (a.R j:ℝ)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ jr (by decide)

theorem exit_bound (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (ok : (run a U).ChannelOK j p ν) (B : Cloud) :
    exit_control (run a U) j p ν B := by
  intro pos A h
  obtain ⟨_,good⟩ := old_completion (l := (run a U).spacing) (p := p) (a := a)
    (ν := ν) (j := j) (A := A) h
  have e := exit_channel n v c s sc rate sp hp ok le_rfl ⟨A,h⟩
    (show Admissible a j p ν A from ⟨good.1,good.2.2.2.1⟩) (refill_admissible (U := U) pos)
  have r := zero_lt_one.trans_le (sc.1.trans (radius_ge n j))
  rwa [mul_div_cancel_right₀ _ (by positivity : (a.R j:ℝ)^2 ≠ 0)] at e

theorem exit_uniform : Uniform D fun r _ => ∀ j, r.Spaced j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → ∀ B, exit_control r j p ν B := by
  intro w
  filter_upwards [test_scale w,local_scale w,rate_scale w] with a t s u
  exact fun n v c U _ j sp p hp ν ok B => exit_bound n v c t s u sp hp ok B

theorem refill_of_geometry (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (rs : RefillScale a)
    (hi : (run a U).Input j) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (ok : (run a U).ChannelOK j p ν)
    (geo : DiscGeometry (run a U) j p ν) : RefillDiscs (run a U) j p ν :=
  discs_of_geometry rs n v hi (fun h _ => prior_bound n v c s sc rate sp hp ok h) geo

end Orient.Swap
