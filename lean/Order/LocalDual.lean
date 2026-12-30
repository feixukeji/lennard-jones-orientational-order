import Order.TraceResolution
import Order.MeanField

/-! Dual inequalities for all details, and for the constant mode when
the mass is at least the inverse square size. The estimate only uses
the restriction of the two quadratic forms to the chart. -/
noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M N d : ℕ} {t c B : ℝ}

lemma mass_iff (hm : 0 < M) (ht : 0 < t) :
    startMass M ≤ t ↔ 1 ≤ √(2*t)*M := by
  refine ⟨fun h => (Mod.large_mass hm h).1,fun h => ?_⟩
  have w := pow_le_pow_left₀ zero_le_one h 2
  rw [one_pow,mul_pow,sq_sqrt (by positivity)] at w
  exact (div_le_iff₀ (by positivity : 0 < 2*(M:ℝ)^2)).mpr (by linarith only [w])

lemma band_cap {k : ℕ} (U : Law d k) (b : Band k) {A B : ℝ}
    (h : b.Dual U A) (le : A ≤ B) : b.Dual U B := by
  obtain ⟨q,m,h⟩ := h
  exact ⟨q,m.trans le,h⟩

theorem local_dual (hm : 16 ≤ M) (ht : 0 < t) (hc : 0 < c)
    (hb : traceFactor c ≤ B) (f : Lattice → Fin N) (U : Law d (N*2))
    (Z : Vec d → ℝ) (nn : ∀ z, 0 ≤ Z z)
    (form : ∀ z w, c*Z w + 2*t*‖w‖^2 ≤ Mod.D₂ U.K z w w)
    (chart : ∀ w, let X := field f (evaluate U.A w)
      Swap.Str.mass₂ (square (patchSize M)) X ≤ ‖w‖^2 ∧
      Swap.Str.gradient (square (patchSize M)) X ≤ 6*Z w)
    {j : ℕ} (hj : j ≤ rootLevel M) (needed : j ≠ 0 ∨ 1 ≤ √(2*t)*M) :
    (levels M f j).Dual U (B*variance (2^j) (Cpl.factor M (√(2*t)))) := by
  let V := variance (2^j) (Cpl.factor M (√(2*t)))
  have vn : 0 ≤ V := by unfold V variance; positivity
  let D := (262144+6144/c) * V
  have le : 2*D ≤ B*V := by
    rw [show 2*D = traceFactor c*V by unfold D traceFactor; ring]
    exact mul_le_mul_of_nonneg_right hb vn
  refine band_cap _ _ (level_dual f U j (by unfold D; positivity : 0 ≤ D) ?_) le
  intro w z v hv
  let P := field f (evaluate U.A w)
  obtain ⟨mass,grad⟩ := part_bounds hj P hv
  have x : (blockSize M j:ℝ)^2*‖part M P j v‖^2 ≤ 4*‖w‖^2 :=
    mass.trans (mul_le_mul_of_nonneg_left (chart w).1 (by norm_num))
  have y (ne : j ≠ 0) : ‖part M P j v‖^2 ≤ 6144*Z w :=
    (grad ne).trans ((mul_le_mul_of_nonneg_left (chart w).2 (by norm_num : (0:ℝ) ≤ 1024)).trans_eq
      (by ring))
  rcases le_or_gt 1 (√(2*t)*M) with large|small
  · exact variance_bound hm ((mass_iff (by omega) ht).mpr large) hj hc (sq_nonneg _)
      (sq_nonneg _) (nn w) x y (form z w)
  have e : V = 1 := by
    have q : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    simp only [V,variance,Cpl.factor,max_eq_left small.le,sqrt_one,one_pow,div_one,
      min_eq_left (one_le_pow₀ q)]
  have edge := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖w‖^2)).trans (form z w)
  rw [show D = 262144+6144/c by unfold D; rw [e,mul_one]]
  refine (y (needed.resolve_right small.not_ge)).trans ?_
  rw [show 6144*Z w = 6144/c*(c*Z w) by field_simp]
  exact mul_le_mul (le_add_of_nonneg_left (by norm_num)) edge (mul_nonneg hc.le (nn w))
    (by positivity)

lemma torus_forms {L : ℕ} {a : Params} {U : Correction} {x C : ℝ}
    (p : Mod.Valid a U x c C L) (hm : 16 ≤ M) (le : M ≤ L)
    (pt : 0 < t) (k n : ℕ) {f : Lattice → Fin N} {r : Fin N ↪ Sites L} {i : Sites L}
    (h : Covers (square (patchSize M)) f r i) :
    ∀ w, let X := field f (evaluate (p.chart k n pt (Mod.embed r)).A w)
      Swap.Str.mass₂ (square (patchSize M)) X ≤ ‖w‖^2 ∧
      Swap.Str.gradient (square (patchSize M)) X ≤ 6*Mod.edges ((Mod.pack L).symm w) := by
  intro w X
  let S := square (patchSize M)
  let u := (Mod.pack L).symm w
  let Y := blockField i u
  have eq (v) (hv : v ∈ S) : X v = Y v := h.evaluate_field w v hv
  have lo := (scale_bounds hm).1
  obtain ⟨mass,grad⟩ := field_bounds (M := L) (n := patchSize M) (by omega) (by omega) i u
  constructor
  · refine le_trans (le_of_eq ?_) (mass.trans_eq (Mod.unpack_sq w))
    exact sum_congr rfl fun v hv => by rw [eq v hv]
  refine le_trans (le_of_eq ?_) grad
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a,b⟩ := mem_filter.mp he
  rw [eq _ b,eq _ (mem_product.mp a).1]

end Orient.Vib.Block
