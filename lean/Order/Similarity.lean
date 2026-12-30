import Order.Cyclic

noncomputable section
open LJ LJ.Local
namespace Orient

def unitCoord (θ ℓ : ℝ) (x : Plane) := ℓ⁻¹ • (rotP θ).symm x

def hexagon (ℓ q : ℝ) (Y : Set Plane) (p : Plane) : Prop := ∃ ν : Fin 6 → Plane,
  (∀ k, ν k ∈ Y ∧ ν k ≠ p) ∧ (∀ z ∈ Y, z ≠ p → ‖z - p‖ ≤ 13 / 10 * ℓ → ∃ k, ν k = z) ∧
  (∀ k, |‖ν k - p‖ ^ 2 - ℓ ^ 2| ≤ q * ℓ ^ 2) ∧
  (∀ k, |‖ν (k + 1) - ν k‖ ^ 2 - ℓ ^ 2| ≤ q * ℓ ^ 2) ∧
  ∀ k, 0 < Local.cross (ν k - p) (ν (k + 1) - p)

theorem unit_cross (θ ℓ : ℝ) (u v : Plane) :
    Local.cross (unitCoord θ ℓ u) (unitCoord θ ℓ v) = ℓ⁻¹ ^ 2 * Local.cross u v := by
  have rot (a b : Plane) : Local.cross (rotP θ a) (rotP θ b) = Local.cross a b := by
    simp only [Local.cross, rotP_apply0, rotP_apply1]
    linear_combination (a 0 * b 1 - a 1 * b 0) * Real.sin_sq_add_cos_sq θ
  rw [← rot (unitCoord θ ℓ u) (unitCoord θ ℓ v)]
  simp only [unitCoord, map_smul, LinearIsometryEquiv.apply_symm_apply,
    Local.cross, PiLp.smul_apply, smul_eq_mul]
  ring

theorem unit_star {ℓ q : ℝ} (θ : ℝ) (hl : 0 < ℓ) (hq : q ≤ 1/100)
    (S : Set Plane) (x : Plane) (hx : x ∈ S) :
    Good ℓ q S x ↔ hexagon 1 q (unitCoord θ ℓ '' S) (unitCoord θ ℓ x) := by
  set f := unitCoord θ ℓ with hf
  have inj : Function.Injective f := fun _ _ e =>
    (rotP θ).symm.injective ((smul_right_inj (inv_ne_zero hl.ne')).mp e)
  have sub (a b : Plane) : f a - f b = f (a - b) := by
    simp only [hf, unitCoord, map_sub, smul_sub]
  have nrm (a b : Plane) : ‖f a - f b‖ = ‖a - b‖ / ℓ := by
    rw [sub, hf, unitCoord, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hl).le, LinearIsometryEquiv.norm_map, div_eq_inv_mul]
  have rad (y : Plane) : ‖f y - f x‖ ≤ 13 / 10 ↔ ‖y - x‖ ≤ 13 / 10 * ℓ := by
    rw [nrm, div_le_iff₀ hl]
  have len (a b : Plane) : |‖f a - f b‖ ^ 2 - 1| ≤ q ↔ err ℓ (a - b) ≤ q := by
    rw [nrm, div_pow, err]
  have ccw (a b : Plane) : 0 < Local.cross (f a - f x) (f b - f x) ↔
      0 < Local.cross (a - x) (b - x) := by
    rw [sub, sub, hf, unit_cross,
      mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr hl))]
  simp only [hexagon, one_pow, mul_one]
  constructor
  · rintro ⟨_, v, _, hm, hc, ht⟩
    refine ⟨fun i => f (v i), fun i => ⟨Set.mem_image_of_mem f (hm i).1, inj.ne (hm i).2.1⟩,
      ?_, fun i => (len _ _).mpr (ht i).1, fun i => (len _ _).mpr (ht i).2.1,
      fun i => (ccw _ _).mpr (ht i).2.2⟩
    rintro _ ⟨y, hy, rfl⟩ hne hd
    obtain ⟨i, rfl⟩ := hc y hy ⟨fun e => hne (congrArg f e), (rad y).mp hd⟩
    exact ⟨i, rfl⟩
  · rintro ⟨ν, hm, hc, hr, hs, ht⟩
    -- The two length tests and the positive turns rule out repeated spokes.
    have hi : Function.Injective (fun i => ν i - f x) := by
      apply Cyclic.spokes_injective zero_lt_one hq
      intro i
      simp only [SunHu.lengthOK, one_pow, div_one, sub_sub_sub_cancel_right]
      exact ⟨hr i, hs i, ht i⟩
    choose v hv he using fun i => (hm i).1
    have eq : ν = fun i => f (v i) := funext fun i => (he i).symm
    subst ν
    refine ⟨hx, v, fun i j e => hi (congrArg (fun y => f y - f x) e),
      fun i => ⟨hv i, fun e => (hm i).2 (congrArg f e), (rad _).mp ?_⟩, ?_,
      fun i => ⟨(len _ _).mp (hr i), (len _ _).mp (hs i), (ccw _ _).mp (ht i)⟩⟩
    · apply le_of_sq_le_sq _ (by norm_num)
      linarith [(abs_le.mp (hr i)).2]
    · intro y hy hn
      obtain ⟨i, e⟩ := hc (f y) (Set.mem_image_of_mem f hy) (inj.ne hn.1) ((rad y).mpr hn.2)
      exact ⟨i, inj e⟩

end Orient
