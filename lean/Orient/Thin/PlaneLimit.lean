import Orient.Thin.Transfer

/-! Pointwise convergence on every face of a labelled sector, using only
the deletion part of the volume estimate. -/
noncomputable section
open Set Filter Topology LJ
open scoped Classical ContDiff
namespace Orient.Thin
variable {k : ℕ} {U : Correction} {η L b : ℝ}

def growing (n : ℕ) : Period := ⟨8*(n+1),0,by positivity⟩

lemma grows : Tendsto (fun n => (growing n).L) atTop atTop :=
  tendsto_atTop_mono (fun n => by
    change (n : ℝ) ≤ 8*(n+1); linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop

def restrictIdx (A : Finset (Fin k)) (i : Fin A.card) : Fin k := (A.equivFin.symm i).val

lemma restrict_inj (A : Finset (Fin k)) : Function.Injective (restrictIdx A) :=
  fun _ _ e => A.equivFin.symm.injective (Subtype.ext e)

lemma restrict_sector (q : Option Period) (U : Correction) (σ : Fin k → Bits) (x : Args k)
    (A : Finset (Fin k)) (B : Finset (Fin A.card)) :
    sector q U (σ ∘ restrictIdx A) (x ∘ restrictIdx A) B =
      sector q U σ x (B.image (restrictIdx A)) := by
  rw [sector,sector,Finset.image_image]; rfl

lemma restrict_full (A : Finset (Fin k)) : Finset.univ.image (restrictIdx A) = A := by
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact (A.equivFin.symm j).property
  · intro h
    exact Finset.mem_image.mpr ⟨A.equivFin ⟨i,h⟩,Finset.mem_univ _,
      by simp [restrictIdx]⟩

lemma restrict_full_sector (q : Option Period) (U : Correction) (σ : Fin k → Bits) (x : Args k)
    (A : Finset (Fin k)) :
    sector q U (σ ∘ restrictIdx A) (x ∘ restrictIdx A) Finset.univ = sector q U σ x A := by
  rw [restrict_sector,restrict_full]

lemma face_smooth (h : Regular η L U) (q : Option Period) (hq : ∀ a, q = some a → L ≤ a.L)
    (σ : Fin k → Bits) {x : Args k} (hx : ∀ i j, i ≠ j → η < sepDist q (x i) (x j))
    (A : Finset (Fin k)) :
    ContDiffAt ℝ (if q.isSome then 7 else 6) (fun y => sector q U σ y A) x := by
  have hc : ContDiff ℝ (if q.isSome then 7 else 6) (fun z : Args k => z ∘ restrictIdx A) :=
    contDiff_pi.mpr fun i => contDiff_apply _ _ _
  have h1 := h.2.2 q hq _ (x ∘ restrictIdx A) (σ ∘ restrictIdx A) fun i j hij =>
    hx _ _ (fun e => hij (restrict_inj A e))
  simp_rw [← restrict_full_sector q U σ _ A]
  exact h1.comp (f := fun z : Args k => z ∘ restrictIdx A) x hc.contDiffAt

lemma erase_limit (hv : volBound η L U b) (hb : 0 ≤ b)
    (σ : Fin k → Bits) {x : Args k} (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖) (i : Fin k) :
    Tendsto (fun n => sector (some (growing n)) U σ x Finset.univ -
      sector (some (growing n)) U σ x (Finset.univ.erase i)) atTop
      (𝓝 (sector none U σ x Finset.univ - sector none U σ x (Finset.univ.erase i))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => b / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  have hball : ∀ᶠ n : ℕ in atTop, ∀ j, ‖x j‖ ≤ (n : ℝ)/2 := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*‖x j‖))]
      with n hn
    change 2*‖x j‖ ≤ n at hn
    linarith
  filter_upwards [hball,grows.eventually (eventually_ge_atTop L),eventually_ge_atTop 4]
    with n hn hL h4
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have h := hv (growing n) hL 0 n (by simp [growing]) k x σ (i,none)
    (fun j => mem_closedBall_zero_iff.mpr (by linarith [hn j])) hx
  simp only [mixed,sub_zero] at h
  rw [Real.norm_eq_abs]
  refine h.trans (div_le_div_of_nonneg_left hb (by linarith) ?_)
  have h1 : 1 ≤ 1 + (n : ℝ) - ‖x i‖ := by linarith [hn i]
  have h2 : (n : ℝ) ≤ (1 + (n : ℝ) - ‖x i‖)^2 := by
    nlinarith [hn i,sq_nonneg ((1+(n : ℝ)-‖x i‖) - 1)]
  exact h2.trans (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4))

theorem sector_limit (h : Regular η L U) (hv : volBound η L U b) (hb : 0 ≤ b)
    (σ : Fin k → Bits) {x : Args k} (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖) (A : Finset (Fin k)) :
    Tendsto (fun n => sector (some (growing n)) U σ x A) atTop (𝓝 (sector none U σ x A)) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|ha
    · simp [e,sector,h.1]
    obtain ⟨i,hi⟩ := ha
    let j := A.equivFin ⟨i,hi⟩
    have hj : restrictIdx A j = i := by simp [restrictIdx,j]
    have hl := erase_limit hv hb (σ ∘ restrictIdx A) (x := x ∘ restrictIdx A)
      (fun _ _ h => hx _ _ (fun e => h (restrict_inj A e))) j
    simp only [restrict_sector, Finset.image_erase (restrict_inj A),restrict_full,hj] at hl
    simpa only [sub_add_cancel] using hl.add (ih _ (Finset.erase_ssubset hi))

end Orient.Thin
