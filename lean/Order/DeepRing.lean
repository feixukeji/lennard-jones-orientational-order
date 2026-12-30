import Orient.Rec.Clean
import Orient.Rec.Fibre.Walls

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem scales_deep (w : Window) : ∀ᶠ a in table w, ∀ i : ℕ, ∀ k ≤ a.topBit i,
    a.deepFactor*2^k ≤ (a.R i:ℝ)/1024 := by
  have large : ∀ᶠ a in table w, 0 < a.deepFactor ∧
      ∀ i, 1 ≤ (a.R i:ℝ) ∧ (1024*a.deepFactor)^4 ≤ (a.R i:ℝ) := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 6 < 26) 0,knobs_large (by decide : 14 < 26) 0]
      with h hd hB
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((1024*h 6)^4)]
      with β hβ big
    intro t _
    refine ⟨hd,fun i => ?_⟩
    have bp : 0 < ⌈h 14⌉₊ := Nat.ceil_pos.mpr hB
    have le : β ≤ ((⌈β^2⌉₊*⌈h 14⌉₊^i:ℕ):ℝ) :=
      (le_self_pow₀ hβ (by decide : (2:ℕ) ≠ 0)).trans ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos bp _))))
    exact ⟨hβ.trans le,big.trans le⟩
  filter_upwards [large] with a h
  intro i k hk
  let t := (a.R i:ℝ)
  have ht : 1 ≤ t := (h.2 i).1
  have hd := h.1
  have factor : 1024*a.deepFactor ≤ t^(1/4:ℝ) := by
    have u := Real.rpow_le_rpow (by positivity) (h.2 i).2 (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 1024*a.deepFactor)] at u
    norm_num at u
    exact u
  have one : 1 ≤ t^(3/4:ℝ) := Real.one_le_rpow ht (by norm_num)
  have bit : 2^k ≤ ⌊t^(3/4:ℝ)⌋₊ :=
    (Nat.pow_le_pow_right (by decide) hk).trans
      (Nat.pow_log_le_self _ (Nat.floor_pos.mpr one).ne')
  have upper : (2:ℝ)^k ≤ t^(3/4:ℝ) :=
    le_trans (by exact_mod_cast bit) (Nat.floor_le (zero_le_one.trans one))
  have prod := mul_le_mul factor upper (by positivity) (by positivity)
  rw [← Real.rpow_add (zero_lt_one.trans_le ht),show (1/4:ℝ)+3/4 = 1 by norm_num,
    Real.rpow_one,mul_assoc] at prod
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 1024)).mpr prod

theorem deep_ring {r : Run} {j i : ℕ} {B : Book} {p : Period} {X : Cloud}
    {N : ℕ → Finset Plane} {c : Plane} {γ : ℝ}
    (hx : r.admissible j p X) (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j)
    (hb : 1 < r.a.B) (hr : LargeR r.a) (he : r.a.ε ≤ 1/4)
    (scale : ∀ k ≤ r.a.topBit i, r.a.deepFactor*2^k ≤ (r.a.R i:ℝ)/1024)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1) :
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q →
    ∀ u : Fin b.free, 8*step r j i ≤ sepDist p c (b.lift u) →
      sepDist p c (b.lift u) ≤ 100000*step r j i →
      ∀ k ≤ r.a.topBit i, deep r j p b (∫ x, x ∂Q) u k := by
  intro b Q onP u low high k hk
  have key : b.K = fixed r j p X := by
    unfold b
    rw [eq]
    rfl
  have clear (x : Plane) (hx' : x ∈ b.K) : 2*step r j i ≤ sepDist p (b.lift u) x := by
    rw [key] at hx'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (fixed_subset hx')
    by_contra! close
    have back := p.sep_triangle c z.1 (b.lift u)
    rw [p.sep_symm z.1 (b.lift u)] at back
    have front := p.sep_triangle c (b.lift u) z.1
    exact (clean_band hx hb hr net hij.le hc z hz
      (by linarith only [low,close,back,net.pos i])
      (by linarith only [high,close,front,net.pos i])).1 hx'
  obtain ⟨_,_,_,pins,dom,_,_,_,rel,_⟩ := (enc γ lo hi p).2 X hx
  have : IsProbabilityMeasure Q := onP.1
  have mean : b.rel p r.a.ε b.lift (∫ x, x ∂Q) :=
    Record.rel_mean onP.2.1 (onP.2.2.mono rel)
  have size : r.a.deepFactor*2^k*r.spacing j ≤ step r j i := by
    rw [step,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (scale k hk) (spacing_pos hx).le
  refine ⟨hk.trans (monotone_nat_of_le_succ (Concrete.top_mono hb) hij.le),fun x h => ?_⟩
  have far := clear x h
  change b.K = univ.image (fun m => p.wrap (b.pin m)) at pins
  rw [pins] at h
  obtain ⟨m,_,rfl⟩ := mem_image.mp h
  rw [p.wrap_eq (dom m)] at far ⊢
  refine size.trans (le_trans ?_ (Record.rel_lower mean (by linarith only [he]) (.inr u) (.inl m)))
  change step r j i ≤ (1-r.a.ε)*sepDist p (b.lift u) (b.pin m)
  linarith only [far,net.pos i,mul_le_mul_of_nonneg_right he (p.sep_nonneg (b.lift u) (b.pin m))]

end Orient.Rec
