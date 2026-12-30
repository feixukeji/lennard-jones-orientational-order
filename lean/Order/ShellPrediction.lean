import Order.ShellBand

/-! Predictions in the lifted sample. The same rigid motion is kept
throughout a walk; each step changes its local approximation by at
most a constant times the square root of the annular error. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def follows (R : ℕ) (l e : ℝ) (F : Plane → Plane) (T : Patch) (k : ℕ)
    (v : Lattice) (P : Patch) :=
  let n := walkRadius R
  ∃ θ, gridEnergy (F ∘ P-idealMotion 0 θ l) v n ≤ e^2 ∧
    ∀ z, rad z ≤ 8*R → ‖rigidAt (F ∘ P) v n θ l z-T z‖ ≤ k*(20000000*e)

variable {R k : ℕ} {l e δ ε : ℝ} {S : Set Plane} {c t : Plane} {F : Plane → Plane}
  {v w z : Lattice} {P W T : Patch} {α : ℝ}

lemma walk_inner (_hr : 1000000 ≤ R) (h : readZone R v) (d : hex (z-v) ≤ 4*walkRadius R+1) :
    walkZone R z := by
  have a := rad_sum (z-v) v
  have b := rad_dist z (z-v)
  rw [sub_add_cancel] at a
  rw [sub_sub_cancel] at b
  have q : rad (z-v) ≤ hex (z-v) := le_max_left _ _
  unfold walkZone shell
  unfold readZone shell at h
  unfold walkRadius at d
  omega

lemma zone_walk (_hr : 1000000 ≤ R) (h : ringZone R v) : walkZone R v := by
  unfold walkZone shell
  unfold ringZone at h
  constructor <;> omega

lemma walk_span (hr : 1000000 ≤ R) (h : walkZone R v) (d : rad (z-v) ≤ walkRadius R) :
    rad z ≤ 8*R := by
  have a := rad_sum (z-v) v
  rw [sub_add_cancel] at a
  have := h.2
  unfold walkRadius at d
  omega

lemma walk_extend (hr : 1000000 ≤ R) (hl : 0 < l) (he : 0 ≤ e)
    (a : walkZone R v) (jump : rad (w-v) ≤ walkRadius R/4)
    (prev : follows R l e F T k v P)
    (same : ∀ x ∈ gridBox w (walkRadius R), W x = P x)
    {φ : ℝ} (fit : gridEnergy (F ∘ W - idealMotion 0 φ l) w (walkRadius R) ≤ e^2) :
    follows R l e F T (k+1) w W := by
  obtain ⟨θ,now,gap⟩ := prev
  refine ⟨φ,fit,fun z hz => ?_⟩
  have le : rad (z-v) ≤ 16000*walkRadius R :=
    (rad_dist z v).trans (by have := a.2; have := (walk_bounds hr).2.2; omega)
  have next := overlap_gap hl (walk_bounds hr).1 he now fit jump
    (fun x _ m => congrArg F (same x m).symm) le
  rw [norm_sub_rev] at next
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add next (gap z hz)).trans ?_)
  push_cast
  linarith only [he]

lemma track_error (hr : 1000000 ≤ R) (he : 0 ≤ e) (hk : k ≤ 320000)
    (a : walkZone R v) (h : follows R l e F T k v P)
    (d : rad (z-v) ≤ walkRadius R) :
    ‖F (P z)-T z‖ ≤ 6*(walkRadius R:ℝ)*e + 10^13*e := by
  obtain ⟨θ,fit,near⟩ := h
  have n := (walk_bounds hr).1
  have step := grid_point (by omega) he fit d
  have le : (k:ℝ) ≤ 320000 := by exact_mod_cast hk
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add step
    ((near _ (walk_span hr a d)).trans ?_))
  linarith only [mul_le_mul_of_nonneg_right le he,he]

lemma sample_error (hr : 1000000 ≤ R) (hl : 0 < l) (le : l ≤ 1)
    (he : 0 ≤ e) (eps : 0 ≤ ε) (acc : 10^8*ε ≤ δ) (prec : 10^18*e ≤ δ)
    (drift : ∀ y ∈ S, ‖F y-y‖ ≤ ε*‖y-c‖)
    (hk : k ≤ 320000) (a : walkZone R v) (g : LocalChart S l (walkRadius R) v P)
    (loc : alongBand R l c (P v)) (h : follows R l e F T k v P)
    (d : rad (z-v) ≤ walkRadius R) :
    ‖P z-T z‖ ≤ δ*R/1000000 := by
  have hn := (walk_bounds hr).1
  obtain ⟨m,near,_⟩ := g.facts hn hl (grid_mem.mpr (Nat.le_succ_of_le d))
  have rad := (band_dist hl loc near).2.trans
    (mul_le_of_le_one_right (by positivity) le)
  have first := (norm_sub_rev _ _).trans_le ((drift _ m).trans (mul_le_mul_of_nonneg_left rad eps))
  have rn : (1000000:ℝ) ≤ R := by exact_mod_cast hr
  have size : 512*(walkRadius R:ℝ) ≤ R := by exact_mod_cast (walk_bounds hr).2.1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F (P z)) _).trans
    ((add_le_add first (track_error hr he hk a h d)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right rn he,
    mul_le_mul_of_nonneg_right size he,mul_le_mul_of_nonneg_right acc (Nat.cast_nonneg (α := ℝ) R),
    mul_le_mul_of_nonneg_right prec (Nat.cast_nonneg (α := ℝ) R),he,mul_nonneg eps
      (Nat.cast_nonneg (α := ℝ) R)]

lemma sample_band (hr : 1000000 ≤ R) (hl : 0 < l) (small : δ ≤ l)
    (loc : ‖t-c‖ ≤ 2*l) (a : walkZone R v) {x : Plane}
    (near : ‖x-idealMotion t α l v‖ ≤ δ*R/1000000) : alongBand R l c x := by
  have m : ‖x-c-rotP α (triPoint l v)‖ ≤ δ*R/1000000+2*l := by
    rw [sub_right_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ t _).trans (add_le_add ?_ loc)
    rw [sub_sub,add_comm (rotP α _)]
    exact near
  have gap := abs_le.mp ((abs_norm_sub_norm_le _ _).trans m)
  rw [LinearIsometryEquiv.norm_map] at gap
  have lower : (R:ℝ) ≤ 2*rad v+6 := by
    exact_mod_cast (show R ≤ 2*rad v+6 by have := a.1; omega)
  have upper : (rad v:ℝ) ≤ 7*R+2 := by exact_mod_cast a.2
  have big : (1000000:ℝ) ≤ R := by exact_mod_cast hr
  obtain ⟨lo,hi⟩ := Swap.Str.tri_bounds hl v
  constructor <;> linarith only [gap.1,gap.2,lo,hi,hl,mul_le_mul_of_nonneg_right lower hl.le,
    mul_le_mul_of_nonneg_right upper hl.le,mul_le_mul_of_nonneg_right big hl.le,
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) R)]

end Orient.Rec
