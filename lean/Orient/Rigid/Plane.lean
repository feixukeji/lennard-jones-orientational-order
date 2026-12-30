import Orient.Records
import LJLocal.PointLat

open LJ LJ.Local Metric
noncomputable section
namespace Orient.Rigid

abbrev T := triPoint 1
def E : Plane := !₂[1,0]
def J : Plane := !₂[0,1]

@[simp] lemma norm_E : ‖E‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  simp [norm_sq_coord, E]

@[simp] lemma norm_J : ‖J‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  simp [norm_sq_coord, J]

lemma turn (v : Plane) : ∃ θ, rotP θ (‖v‖ • E) = v := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  have h := norm_pos_iff.mpr hv
  obtain ⟨θ,hθ⟩ := exists_rotP (u := (aLJ / ‖v‖) • v) (by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg aLJ_pos.le h.le), div_mul_cancel₀ _ h.ne'])
  have he : ev (1,0) = aLJ • E := by
    apply plane_ext <;> simp [ev_apply0, ev_apply1, E]
  rw [he, map_smul] at hθ
  refine ⟨θ, ?_⟩
  have ha := aLJ_pos.ne'
  rw [map_smul, ← smul_right_inj (show (aLJ / ‖v‖ : ℝ) ≠ 0 by positivity),
    smul_smul, div_mul_cancel₀ _ h.ne', hθ]

lemma turn_to (v w : Plane) : ∃ θ, dist (rotP θ v) w = |‖v‖ - ‖w‖| := by
  obtain ⟨a, ha⟩ := turn v
  obtain ⟨b, hb⟩ := turn w
  have comp (x : Plane) : rotP (b-a) (rotP a x) = rotP b x := by
    apply plane_ext <;> simp only [rotP_apply0, rotP_apply1, Real.cos_sub, Real.sin_sub]
    · linear_combination (Real.cos b * x 0 - Real.sin b * x 1) * Real.sin_sq_add_cos_sq a
    · linear_combination (Real.sin b * x 0 + Real.cos b * x 1) * Real.sin_sq_add_cos_sq a
  refine ⟨b-a, ?_⟩
  conv_lhs => rw [← ha, comp]; rhs; rw [← hb]
  rw [(rotP b).isometry.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, norm_E,
    Real.norm_eq_abs, mul_one]

lemma rot_gap (a b : ℝ) (v : Plane) :
    dist (rotP a v) (rotP b v) = dist (rotP a E) (rotP b E) * ‖v‖ := by
  apply (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).mp
  simp only [mul_pow, dist_eq_norm, norm_sq_coord, PiLp.sub_apply,
    rotP_apply0, rotP_apply1, E]
  simp
  ring

lemma rot_cross (a : ℝ) (u v : Plane) :
    Local.cross (rotP a u) (rotP a v) = Local.cross u v := by
  simp only [Local.cross, rotP_apply0, rotP_apply1]
  linear_combination (u 0 * v 1 - u 1 * v 0) * Real.sin_sq_add_cos_sq a

lemma cross_bound (x y : Plane) : |Local.cross x y| ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, cross_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

lemma cross_change (x y x' y' : Plane) :
    Local.cross x y - Local.cross x' y' ≤ dist x x' * ‖y‖ + ‖x'‖ * dist y y' := by
  have he : Local.cross x y - Local.cross x' y' =
      Local.cross (x-x') y + Local.cross x' (y-y') := by
    simp only [Local.cross, PiLp.sub_apply]; ring
  rw [he, dist_eq_norm, dist_eq_norm]
  exact add_le_add (le_trans (le_abs_self _) (cross_bound _ _))
    (le_trans (le_abs_self _) (cross_bound _ _))

lemma lattice_sep {i j : Lattice} (h : dist (T i) (T j) < 1) : i = j := by
  by_contra hn
  have hpos : (1 : ℝ) ≤ OAI.SharpPlanar.hexNat (i-j) := by
    exact_mod_cast OAI.SharpPlanar.hexNat_pos (sub_ne_zero.mpr hn)
  rw [dist_eq_norm, triPoint_sub] at h
  have hs := norm_triPoint_sq 1 (i-j)
  nlinarith [norm_nonneg (T (i-j))]

lemma hex_one {i : Lattice} : hex i = 1 ↔ ∃ k, i = eu k := by
  constructor
  · intro hi
    obtain ⟨k,hk⟩ := hd_step (p := i) (m := 0) (by unfold hd; unfold hex rad at hi; omega)
    refine ⟨k, sub_eq_zero.mp ?_⟩
    unfold hd at hk
    exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
  · rintro ⟨k,rfl⟩
    fin_cases k <;> decide

lemma unit_eq (k : Fin 6) : T (eu k) = rp k E := by
  rw [← lat_eu]
  generalize eu k = p
  apply plane_ext <;> simp [T, triPoint, lat, rot6_apply0, rot6_apply1, E] <;> ring

lemma unit_norm (k : Fin 6) : ‖T (eu k)‖ = 1 := by rw [unit_eq, norm_rp, norm_E]

lemma unit_next (k : Fin 6) : T (eu (k+1)) = rot6 (T (eu k)) := by
  rw [unit_eq, unit_eq]
  fin_cases k
  all_goals try rfl
  change E = rp 6 E
  rw [rp_add_three 3, rp_add_three 0, neg_neg]; rfl

lemma unit_neg (k : Fin 6) : T (eu (k+3)) = -T (eu k) := by
  rw [show k+3 = k+1+1+1 by omega]
  rw [unit_next, unit_next, unit_next, rot6_pow3]

end Orient.Rigid
