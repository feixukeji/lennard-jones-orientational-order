import Orient.Design.Basic
import Orient.Design.Threshold

noncomputable section
open Filter Topology Set
namespace Orient.Concrete

-- Table 1: bounds depending only on earlier choices.
lemma after {i n : ℕ} (hi : i < n) (f : (ℕ → ℝ) → ℝ)
    (hf : ∀ h j, i ≤ j → ∀ x, f (Function.update h j x) = f h) :
    ∀ᶠ h in knobs n, f h < h i := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply eventually_bind.mpr
    by_cases e : i = n
    · subst n
      refine .of_forall fun h => eventually_map.mpr ?_
      filter_upwards [eventually_gt_atTop (f h)] with x hx
      simpa only [hf h i le_rfl,Function.update_self] using hx
    filter_upwards [ih (by omega)] with h hh
    refine eventually_map.mpr (.of_forall fun x => ?_)
    simpa only [hf h n (by omega),Function.update_of_ne e] using hh

lemma tune (w : Window) {q η L Ct ct : ℝ} (hq : 0 < q) (hη : 0 < η) (ht : 0 < ct) :
    ∀ᶠ h in knobs 26, Fixed (sample w q η L Ct ct h 0 0) := by
  obtain ⟨C₀,hC⟩ := interval w
  have pos : ∀ᶠ h in knobs 26, ∀ i : Fin 26, 0 < h i :=
    eventually_all.mpr fun i => knobs_large i.isLt 0
  have rate := after (by decide : 19 < 26) (fun h => 4*h 15*h 17) (by
    intro h j hj x
    simp [Function.update_of_ne (by omega : 15 ≠ j),Function.update_of_ne (by omega : 17 ≠ j)])
  have d := after (by decide : 22 < 26) (fun h => 2*h 21) (by
    intro h j hj x
    simp [Function.update_of_ne (by omega : 21 ≠ j)])
  have c := after (by decide : 24 < 26) (fun h => h 22) (by
    intro h j hj x
    simp [Function.update_of_ne (by omega : 22 ≠ j)])
  filter_upwards [pos,rate,d,c,knobs_large (by decide : 10 < 26) 1,
    knobs_large (by decide : 14 < 26) 4,knobs_large (by decide : 23 < 26) (max 1 C₀),
    knobs_large (by decide : 23 < 26) (C₀^2)] with h hz hr hd hc hn hb h₀ h₁
  have hp (i : ℕ) (hi : i < 26 := by decide) : 0 < h i := hz ⟨i,hi⟩
  refine ⟨rfl,rfl,hC _ (le_max_right _ _ |>.trans h₀.le),hC _ (Real.le_sqrt_of_sq_le h₁.le),
    hq,hη,ht,inv_pos.mpr (hp 7),
    inv_pos.mpr (hp 9),inv_pos.mpr (hp 5),hp 6,inv_pos.mpr (hp 10),
    inv_le_one_of_one_le₀ hn.le,hp 11,?_,inv_pos.mpr (hp 18),inv_pos.mpr (hp 19),
    inv_pos.mpr (hp 16),inv_pos.mpr (hp 20),inv_pos.mpr (hp 17),?_,?_,
    inv_pos.mpr (hp 22),le_trans (le_max_left _ _) h₀.le,inv_pos.mpr (hp 24),
    (inv_anti₀ (hp 22) hc.le)⟩
  · change 4 ≤ ⌈h 14⌉₊
    exact_mod_cast (hb.le.trans (Nat.le_ceil _))
  · change 2 * (h 22)⁻¹ < (h 21)⁻¹
    have := hp 22
    have := hp 21
    field_simp
    linarith
  · change h 15 * (h 19)⁻¹ ≤ (h 17)⁻¹ / 4
    have := hp 19
    have := hp 17
    field_simp
    linarith
end Orient.Concrete

namespace Orient
theorem calibration : Calibration D := by
  intro w
  apply table_iff.mpr
  filter_upwards [self_mem_nhdsWithin] with q hq
  filter_upwards [self_mem_nhdsWithin] with η hη
  intro L _ Ct _ ct ht
  filter_upwards [Concrete.tune w (L := L) (Ct := Ct) (q := q) (η := η) hq hη ht] with h hh
  exact Concrete.ready hh
end Orient
