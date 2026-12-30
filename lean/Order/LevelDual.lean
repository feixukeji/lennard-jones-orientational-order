import Order.BlockBands
import Order.BlockBox

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol Cpl

lemma part_bounds {M j : ℕ} (hj : j ≤ rootLevel M) (P : Patch)
    {v : Lattice} (hv : v ∈ square (patchSize M)) :
    (blockSize M j : ℝ)^2 * ‖part M P j v‖^2 ≤ 4 * Swap.Str.mass₂ (square (patchSize M)) P ∧
    (j ≠ 0 → ‖part M P j v‖^2 ≤ 1024 * Swap.Str.gradient (square (patchSize M)) P) := by
  cases j with
  | zero =>
    refine ⟨?_, fun h => (h rfl).elim⟩
    rw [part, proj, full (size_pos M) hv, show blockSize M 0 = patchSize M by
      simp [blockSize, patchSize]]
    have avg := Swap.Str.mean_square (square (patchSize M)) P
    rw [square_card, Nat.cast_pow] at avg
    exact avg.trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  | succ j =>
    have step := scale_step (M := M) (j := j) hj
    have dv : blockSize M (j+1) ∣ blockSize M j := by rw [step]; exact dvd_mul_left _ _
    have b := pixel_bound (scale_pos _ _) (scale_pos _ _) dv (scale_div M j) step.le P hv
    rw [part, Pi.sub_apply]
    exact ⟨b.2, fun _ => b.1⟩

-- The mass term controls every level, including the constant one. Only the
-- differences of successive averages need the alternative gradient bound.
lemma variance_bound {M j : ℕ} {t c X Y Z H : ℝ}
    (hm : 16 ≤ M) (ht : startMass M ≤ t) (hj : j ≤ rootLevel M) (hc : 0 < c)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (mass : (blockSize M j : ℝ)^2 * X ≤ 4 * Y) (grad : j ≠ 0 → X ≤ 6144 * Z)
    (lower : c*Z + 2*t*Y ≤ H) :
    X ≤ (262144+6144/c) * variance (2^j) (Cpl.factor M (√(2*t))) * H := by
  let q := (2:ℝ)^j
  let y := Cpl.factor M (√(2*t))
  have mp : 0 < M := by omega
  have tp : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  have y₁ : 1 ≤ y^4 := one_le_pow₀ (factor_ge _ _)
  have yp := zero_lt_one.trans_le y₁
  have hH : 0 ≤ H := le_trans (by positivity) lower
  change X ≤ (262144+6144/c) * min 1 (q^8/y^4) * H
  rcases le_or_gt (q^8/y^4) 1 with small | large
  · rw [min_eq_right small]
    have scale : y^4 = 2*t*(M:ℝ)^2 := by
      unfold y
      rw [mass_scale mp ht, startMass, one_div, div_inv_eq_mul]
      ring
    have size : (M:ℝ) ≤ 256 * ((blockSize M j : ℝ) * q^4) := by
      unfold q
      rw [((scale_bounds hm).2.2 j hj).2]
      exact_mod_cast (scale_bounds hm).2.1
    have massH : 2*t*Y ≤ H := (le_add_of_nonneg_left (mul_nonneg hc.le hz)).trans lower
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 6144/c)) (by positivity : 0 ≤ q^8/y^4)) hH)
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ yp]
    calc
      X * y^4 = 2*t*((M:ℝ)^2 * X) := by rw [scale]; ring
      _ ≤ 2*t*((256 * ((blockSize M j : ℝ) * q^4))^2 * X) := by gcongr
      _ = 65536*q^8 * (2*t*((blockSize M j : ℝ)^2 * X)) := by ring
      _ ≤ 65536*q^8 * (2*t*(4*Y)) := by gcongr
      _ = 262144*q^8 * (2*t*Y) := by ring
      _ ≤ 262144*q^8 * H := mul_le_mul_of_nonneg_left massH (by positivity)
  have nz : j ≠ 0 := by
    intro eq
    apply large.not_ge
    rw [div_le_one yp]
    simpa only [q, eq, pow_zero, one_pow] using y₁
  rw [min_eq_left large.le, mul_one]
  have edgeH : c*Z ≤ H := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*Y)).trans lower
  refine (grad nz).trans ?_
  calc
    6144 * Z = 6144/c * (c*Z) := by field_simp
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by norm_num)) edgeH (by positivity) (by positivity)

theorem point_cost {M L j : ℕ} {a : Params} {U : Correction} {x c C t : ℝ}
    (p : Mod.Valid a U x c C L) (hm : 16 ≤ M) (le : M ≤ L)
    (ht : startMass M ≤ t) (hj : j ≤ rootLevel M)
    (i : Sites L) (k n : ℕ) (w z : Vec (Mod.dim L)) (P : Patch)
    (agree : ∀ v ∈ square (patchSize M), P v = periodic ((Mod.pack L).symm w) i v)
    {v : Lattice} (hv : v ∈ square (patchSize M)) :
    ‖part M P j v‖^2 ≤
      (262144+6144/c)*variance (2^j) (Cpl.factor M (√(2*t))) *
        Mod.D₂ (Mod.potential a U k x n t 0) z w w := by
  let u := (Mod.pack L).symm w
  let Q := blockField i u
  have eq (l : ℕ) : proj (blockSize M l) P v = proj (blockSize M l) Q v := by
    unfold proj Concrete.mean
    congr 1
    exact sum_congr rfl fun r hr => agree r (inside (scale_pos M l) (scale_div M l) hv hr)
  have same : part M P j v = part M Q j v := by
    cases j with
    | zero => simpa only [part, blockSize, Nat.sub_zero, patchSize] using eq 0
    | succ j => exact congrArg₂ (· - ·) (eq (j+1)) (eq j)
  rw [same]
  have lo := (scale_bounds hm).1
  obtain ⟨mass, grad⟩ := field_bounds (M := L) (n := patchSize M) (by omega) (by omega) i u
  have norm : squares u = ‖w‖^2 := Mod.unpack_sq w
  obtain ⟨avg, diff⟩ := part_bounds hj Q hv
  refine variance_bound hm ht hj p.forms.lo (sq_nonneg _) (sq_nonneg ‖w‖) (Mod.edges_nn u)
    ?_ ?_ (p.lower k n t 0 z w)
  · exact avg.trans (mul_le_mul_of_nonneg_left (mass.trans_eq norm) (by norm_num))
  intro nz
  exact (diff nz).trans ((mul_le_mul_of_nonneg_left grad (by norm_num : (0:ℝ) ≤ 1024)).trans_eq
    (by ring))

end Orient.Vib.Block
