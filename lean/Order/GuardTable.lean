import Order.GuardTransfer
import Order.MotionPressure

/-! The norm budget is chosen after the pair tolerance. This absorbs
the constant in the joint derivative bounds for the correction. -/
noncomputable section
open LJ Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete FinVol

lemma norm_after_tolerance (w : Window) {P : Params → Prop}
    (h : ∀ η τ : ℝ, 0 < η → 0 < τ → ∃ A ≥ (1:ℝ), ∀ a : Params,
      a.η = η → a.pairTol = τ → listRadius a = radius w → 1 ≤ a.β →
      0 ≤ a.normBudget → A*a.normBudget ≤ 1 → P a) :
    ∀ᶠ a in table w, P a := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  choose A hA bound using fun τ : Set.Ioi (0:ℝ) => h η τ he τ.property
  let K (x : ℝ) := if p : 0 < x then A ⟨x⁻¹,inv_pos.mpr p⟩ else 0
  have large := after (by decide : 10 < 26) (fun f => K (f 3)) (by
    intro f j hj x
    rw [Function.update_of_ne (show 3 ≠ j by omega)])
  filter_upwards [large,knobs_large (by decide : 3 < 26) 0] with f price pos
  have le : A ⟨(f 3)⁻¹,inv_pos.mpr pos⟩ ≤ f 10 := by
    simpa only [K,dite_eq_left pos] using price.le
  have p := (zero_lt_one.trans_le (hA _)).trans_le le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with β hb
  intro t _
  exact bound _ (sample w q η L Ct ct f β t) rfl rfl rfl hb (inv_pos.mpr p).le
    ((mul_le_mul_of_nonneg_right le (inv_pos.mpr p).le).trans_eq (mul_inv_cancel₀ p.ne'))

theorem guard_table (w : Window) :
    ∀ᶠ a in table w, ∀ {l L : ℝ} {U : Correction}, Margin a (l/2) →
      Regular a.η L U → PlaneNorm a.η U a.normBudget →
      ∀ (k : ℕ) (q u v : Patch) (D : ℝ),
      let V := offsets (listRadius a*2^k)
      let z := triPoint l
      let W := (4/63:ℝ)^k
      q 0 = 0 → u 0 = 0 → v 0 = 0 → Apart (l/2) (z+u) (insert 0 V) → 0 ≤ D →
      (∀ i ∈ insert 0 V, ‖u i‖ ≤ D) → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      |listDifference a U V k (z+u) (q+v) - listDifference a U V k z q -
        listDrift a U V k z q u v| ≤ W*D^2 ∧
      |listDrift a U V k z q u v| ≤ W*D ∧
      ∀ (h g : Patch) (H : ℝ), h 0 = 0 → g 0 = 0 → 0 ≤ H →
        (∀ i ∈ insert 0 V, ‖h i‖ ≤ H) → (∀ i ∈ insert 0 V, ‖g i‖ ≤ H) →
        |listDrift a U V k (z+u) (q+v) h g - listDrift a U V k z q h g| ≤ W*D*H := by
  apply norm_after_tolerance
  intro η τ he ht
  obtain ⟨K,hk,step⟩ := difference_taylor he ht (radius_pos w).le
  obtain ⟨C,hc,jet⟩ := difference_line he ht (radius_pos w).le
  obtain ⟨A,_,change⟩ := difference_transfer he ht (radius_pos w).le
  refine ⟨max K (max C A),hk.trans (le_max_left ..),?_⟩
  intro a eta tol rad hβ nn price l L U mar reg norm k q u v D V z W hq hu hv sep dp du dv
  have low : l/2+η < l := by linarith only [eta,he,mar.gap]
  have base : Apart (l/2+η) z (insert 0 V) := tri_apart low _
  have root : z 0 = 0 := triPoint_zero _
  have cmp (X : ℝ) (le : X ≤ max K (max C A)) : X*a.normBudget*W ≤ W :=
    mul_le_of_le_one_left (by unfold W; positivity)
      ((mul_le_mul_of_nonneg_right le nn).trans price)
  rw [← rad] at step jet change
  have x := step mar eta tol hβ reg norm nn k z q u v D root hq hu hv base sep dp du dv
  obtain ⟨_,_,_,y,_⟩ := jet mar eta tol hβ reg norm nn k z q u v D root hq hu hv
    (tri_apart (by linarith only [low,he] : l/2 < l) _) dp du dv
  refine ⟨x.trans (mul_le_mul_of_nonneg_right (cmp K (le_max_left ..)) (sq_nonneg D)),
    y.trans (mul_le_mul_of_nonneg_right (cmp C ((le_max_left ..).trans (le_max_right ..))) dp),?_⟩
  intro h g H hh hg hp dh dg
  exact (change mar eta tol hβ reg norm nn k z q u v h g D H root hq hu hv hh hg base sep dp hp
    du dv dh dg).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (cmp A ((le_max_right ..).trans (le_max_right ..))) dp) hp)

end Orient.Vib.Mod
