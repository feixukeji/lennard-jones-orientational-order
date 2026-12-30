import Orient.Swap.Local
import Order.TestWindows
import Order.RingRange
import Orient.Rec.Fibre.Tests

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

theorem shift_fit {a : Params} {i : ℕ} {ν μ : Channel} {p q : Period} {z : Plane}
    (hr : 64 ≤ a.R i)
    (eq : ∀ v ∈ band a i, liftAt q μ.1 (μ.2.2 v) = liftAt p ν.1 (ν.2.2 v)+z) :
    let R := a.R i
    centre R q μ = centre R p ν + z ∧ matrix R q μ = matrix R p ν ∧
      angle R q μ = angle R p ν ∧ ∀ l v, motion R l q μ v = motion R l p ν v + z := by
  intro R
  have shifted (v : Lattice) (hv : v ∈ Rec.fitDirs) :
      block R q μ v = block R p ν v + z := by
    let D := Concrete.box (R/16)
    let s := Rec.fitSite R v
    have ne : D.Nonempty := ⟨0, by simp [D, Concrete.box]; omega⟩
    have nz : (D.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ne)).ne'
    have sum_eq : (∑ u ∈ D, liftAt q μ.1 (μ.2.2 (u+s))) =
        ∑ u ∈ D, (liftAt p ν.1 (ν.2.2 (u+s)) + z) := by
      refine sum_congr rfl fun u hu => eq _ (Rec.fit_inside hr hv ?_)
      exact mem_image_of_mem (fun w => w+s) hu
    change mean D (fun u => liftAt q μ.1 (μ.2.2 (u+s))) =
      mean D (fun u => liftAt p ν.1 (ν.2.2 (u+s))) + z
    rw [mean, mean, sum_eq, sum_add_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_add, inv_smul_smul₀ nz]
  have xp := shifted (1,0) (by decide)
  have xn := shifted (-1,0) (by decide)
  have yp := shifted (0,1) (by decide)
  have yn := shifted (0,-1) (by decide)
  have c : centre R q μ = centre R p ν + z := by
    simp only [centre, xp, xn, yp, yn]
    module
  have m : matrix R q μ = matrix R p ν := by
    simp only [matrix, xp, xn, yp, yn, add_sub_add_right_eq_sub]
  have ang : angle R q μ = angle R p ν := by simp only [angle, m]
  refine ⟨c, m, ang, fun l v => ?_⟩
  rw [motion, motion, c, ang, add_right_comm]

theorem shift_regular {a : Params} {i : ℕ} {F G P T : Patch} {z : Plane}
    (hr : Rec.LargeR a)
    (mp : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (eq : ∀ v ∈ extend (patch (a.R i) true), G v = F v+z)
    (aff : ∀ v, T v = P v + z) :
    regularity a i G T = regularity a i F P := by
  have diff (v) (hv : v ∈ extend (patch (a.R i) true)) : (G-T) v = (F-P) v := by
    simp only [Pi.sub_apply, eq v hv, aff, add_sub_add_right_eq_sub]
  unfold regularity
  dsimp only
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  · refine prod_congr rfl fun v hv => ?_
    rw [diff v hv]
  · refine prod_congr rfl fun vk hv => ?_
    obtain ⟨m, w, _⟩ := mem_filter.mp hv
    rw [diff _ (in_extended (mem_product.mp m).1), diff _ (in_extended w)]
  · refine prod_congr rfl fun v hv => prod_congr rfl fun k hk => ?_
    obtain ⟨_, lo, hi⟩ := mem_filter.mp hv
    have le := Nat.le_of_lt_succ (mem_range.mp hk)
    have same : lengths G v k = lengths F v k := by
      refine List.map_congr_left fun f hf => congrArg frob ?_
      exact Rec.Fibre.test_shift (z := z) (s := 2^k)
        (X := fun u => G (v+u)) (Y := fun u => F (v+u)) (one_le_pow₀ (by decide))
        (fun u hu => eq _ (in_extended (Rec.margin_inside hr lo hi le hu))) hf
    rw [same]
  · refine prod_congr rfl fun k hk => congrArg List.prod (List.map_congr_left fun D hD => ?_)
    have sub := (Rec.strip_members (mem_Icc.mp hk).1 (mp k hk) hD).1
    have same : mean D (G-T) = mean D (F-P) := by
      unfold mean
      exact congrArg _ (sum_congr rfl fun v hv => diff v (in_extended (sub hv)))
    rw [same]

end Orient.Swap.End
