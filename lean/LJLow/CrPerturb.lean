import LJLow.CrStability

/-! # Stability of active patterns under perturbation of all mobile labels -/

open Set
namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu cross rot6)

variable {N R : ℕ} {S : Finset Site} {ℓ τ : ℝ}
  {x y : Fin N → Plane}

private lemma edge_close {u u' : Plane} (hℓ : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100)
    (hu : |‖u‖ ^ 2 - ℓ ^ 2| ≤ 3 / 2 * τ * ℓ ^ 2) (h : ‖u - u'‖ ≤ τ * ℓ / 20) :
    |‖u'‖ ^ 2 / ℓ ^ 2 - 1| < 2 * τ ∧ ℓ / 2 ≤ ‖u'‖ := by
  have h1 := mul_le_mul_of_nonneg_right ht' (sq_nonneg ℓ)
  have h2 := mul_le_mul_of_nonneg_right ht' hℓ.le
  have h3 := (abs_norm_sub_norm_le u u').trans h
  have hs : ‖u‖ + ‖u'‖ ≤ 4 * ℓ := by
    have : ‖u‖ ≤ 3/2 * ℓ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      linarith [(abs_le.mp hu).2, sq_nonneg ℓ]
    linarith [(abs_le.mp h3).1]
  have h4 : |‖u'‖ ^ 2 - ‖u‖ ^ 2| ≤ τ * ℓ / 20 * (4 * ℓ) := by
    rw [abs_sub_comm, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [mul_comm (‖u‖ + ‖u'‖)]
    exact mul_le_mul h3 hs (by positivity) (by positivity)
  have h5 : |‖u'‖ ^ 2 - ℓ ^ 2| < 2 * τ * ℓ ^ 2 := by
    have h6 := (abs_sub_le (‖u'‖ ^ 2) (‖u‖ ^ 2) (ℓ ^ 2)).trans (add_le_add h4 hu)
    linarith [show 0 < τ * ℓ ^ 2 by positivity]
  constructor
  · have he : ‖u'‖ ^ 2 / ℓ ^ 2 - 1 = (‖u'‖ ^ 2 - ℓ ^ 2) / ℓ ^ 2 := by field_simp
    rwa [he, abs_div, abs_of_pos (by positivity : 0 < ℓ ^ 2), div_lt_iff₀ (by positivity)]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith [(abs_lt.mp h5).1, sq_nonneg ℓ]

private lemma turn_close {u v u' v' : Plane} (hℓ : 0 < ℓ) (hτ : 0 < τ) (ht : τ ≤ 1/100)
    (hu : |‖u‖ ^ 2 - ℓ ^ 2| ≤ 3 / 2 * τ * ℓ ^ 2)
    (hv : |‖v‖ ^ 2 - ℓ ^ 2| ≤ 3 / 2 * τ * ℓ ^ 2)
    (huv : |‖v - u‖ ^ 2 - ℓ ^ 2| ≤ 3 / 2 * τ * ℓ ^ 2)
    (hc : 0 < cross u v) (h1 : ‖u - u'‖ ≤ τ * ℓ / 20) (h2 : ‖v - v'‖ ≤ τ * ℓ / 20) :
    0 < cross u' v' := by
  have ha := Local.hex_step hℓ (by positivity) (by linarith) hu hv huv hc
  have hb := (edge_close hℓ hτ ht hu h1).2
  have hd : ‖v' - rot6 u'‖ ≤ ℓ / 10 := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub v' v (rot6 u')
    have h4 := norm_sub_le_norm_sub_add_norm_sub v (rot6 u) (rot6 u')
    rw [← map_sub, rot6.norm_map] at h4
    rw [norm_sub_rev v' v] at h3
    linarith [mul_le_mul_of_nonneg_right ht hℓ.le]
  have he : cross u' (rot6 u') = Real.sqrt 3 / 2 * ‖u'‖ ^ 2 := by
    rw [Local.cross, Local.rot6_apply0, Local.rot6_apply1, Local.norm_sq_coord]
    ring
  have h3 := (abs_le.mp ((Local.abs_cross_le u' (v' - rot6 u')).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))).1
  have h4 := Local.cross_add_right u' (v' - rot6 u') (rot6 u')
  rw [sub_add_cancel, he] at h4
  have h5 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have hu0 : 0 < ‖u'‖ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖u'‖)]

lemma tag_edge_change (ℓ : ℝ) (x y : Fin N → Plane) (i j : Tag S N) :
    ‖(atTag ℓ x i - atTag ℓ x j) - (atTag ℓ y i - atTag ℓ y j)‖ ≤ 2 * ‖x - y‖ := by
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith [tag_change ℓ x y i, tag_change ℓ x y j])

theorem ActivePattern.persist {i : Fin N} {L : Site → Tag S N} (a : ActivePattern ℓ τ R x i L)
    (hℓ : 0 < ℓ) (ht : 0 < τ) (ht' : τ ≤ 1/100) (hy : ‖x - y‖ < τ * ℓ / 40) :
    IsPattern ℓ τ R (frozenConf ℓ S y) (y i) (atTag ℓ y ∘ L) := by
  have move := fun j k : Tag S N => (tag_edge_change ℓ x y j k).trans
    (show 2 * ‖x - y‖ ≤ τ * ℓ / 20 by linarith)
  have far : ∀ v ∈ patSet R, ∀ j, j ≠ L v → 8 / 10 * ℓ < ‖atTag ℓ y j - atTag ℓ y (L v)‖ := by
    intro v hv j hj
    linarith [a.sep v hv j hj, tag_lower ℓ x y j (L v), mul_le_mul_of_nonneg_right ht' hℓ.le]
  refine ⟨by rw [Function.comp_apply, a.center]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    rw [← tag_range]; exact ⟨L v,rfl⟩
  · intro v hv w hw h
    by_contra hne
    have h1 := far w hw (L v) (fun e => hne (a.base.inj hv hw (congrArg (atTag ℓ x) e)))
    change atTag ℓ y (L v) = atTag ℓ y (L w) at h
    rw [h, sub_self, norm_zero] at h1
    linarith
  · intro v hv k hk
    exact (edge_close hℓ ht ht' (a.edge v hv k hk) (move _ _)).1
  · intro v hv k hk hk'
    refine turn_close hℓ ht ht' (a.edge v hv k hk) (a.edge v hv _ hk') ?_
      (a.base.orient v hv k hk hk') (move _ _) (move _ _)
    have e : v + eu (k + 1) = v + eu k + eu (k + 2) := by rw [Local.eu_add_two]; abel
    rw [sub_sub_sub_cancel_right, e]
    exact a.edge _ hk _ (e ▸ hk')
  · intro v hv z hz hn
    rw [← tag_range] at hz
    obtain ⟨j,rfl⟩ := hz
    exact far v hv j (fun h => hn (congrArg (atTag ℓ y) h))

end LJ.Low
