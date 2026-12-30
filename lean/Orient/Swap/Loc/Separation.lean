import Orient.Swap.Loc.Near

/-! If two supplied sites are close in physical distance and one belongs
to the middle collar, they must be equal or joined by a lattice edge. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j R : ℕ} {p q : Period} {ν : Channel}
  {e : Seam} {v w : Lattice} {l : ℝ} {x y z : Plane}

lemma tri_upper (_hl : 0 < l) (v : Lattice) : ‖triPoint l v‖ ≤ 1.75*l*rad v := by
  have b : |(v.1:ℝ)| ≤ rad v := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (le_max_left _ _)
  have c : |(v.2:ℝ)| ≤ rad v := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (le_max_right _ _)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) b 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at h₁ h₂
  have t : (OAI.SharpPlanar.hexNat v:ℝ) ≤ 3*(rad v:ℝ)^2 := by
    rw [hexNat_cast]
    nlinarith [sq_nonneg ((v.1:ℝ)-v.2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_triPoint_sq]
  linarith [mul_le_mul_of_nonneg_left t (sq_nonneg l),sq_nonneg (l*rad v)]

lemma motion_dist (R : ℕ) (l : ℝ) (p : Period) (ν : Channel) (w v : Lattice) :
    ‖motion R l p ν w-motion R l p ν v‖ = ‖triPoint l (w-v)‖ := by
  rw [motion,motion,add_sub_add_left_eq_sub,← map_sub,LinearIsometryEquiv.norm_map,triPoint_sub]

lemma motion_upper (s : BandSize a j l) {b : ℝ}
    (near : ‖x-motion (a.R j) l p ν v‖ ≤ smallDisp (a.R j) l)
    (h : (rad v:ℝ) ≤ b*a.R j) :
    ‖x-centre (a.R j) p ν‖ ≤ (1.75*b+0.001)*(l*a.R j) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (motion (a.R j) l p ν v) _).trans ?_
  rw [motion,add_sub_cancel_left,LinearIsometryEquiv.norm_map]
  apply (add_le_add near ((tri_upper s.pos _).trans
    (mul_le_mul_of_nonneg_left h (by linarith [s.pos] : 0 ≤ 1.75*l)))).trans_eq
  unfold smallDisp
  ring

lemma period_long (sc : LocalScale a) (s : BandSize a j ((run a U).spacing j))
    (hp : a.radius j ≤ p.L) (ref : (run a U).reference j q) (e : Seam) :
    100*((run a U).spacing j*a.R j) ≤ (seamPeriod p q e).L := by
  rw [seamPeriod]
  split
  · rw [show q.L = a.M j*(run a U).spacing j from ref,Params.M,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  refine le_trans ?_ hp
  rw [Params.radius,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [sc.2.2.2.1,s.upper,s.pos]) (by positivity)

lemma no_shift {u : Lattice} (s : BandSize a j l) (big : 100*(l*a.R j) ≤ p.L)
    (hx : ‖x-z‖ ≤ 88*(l*a.R j)) (hy : ‖y-z‖ ≤ 9*(l*a.R j))
    (near : ‖x+p.shift u-y‖ < 1.4*l) : u = 0 := by
  by_contra ne
  have g := norm_sub_le (x+p.shift u-y) (x-y)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at g
  have t := s.unit
  unfold smallDisp at t
  rw [norm_sub_rev y] at hy
  linarith [shift_large p ne,norm_sub_le_norm_sub_add_norm_sub x z y,s.pos]

lemma seam_range (s : BandSize a j ((run a U).spacing j)) (c : a.Cold)
    (he : e ∈ (run a U).seams j p ν)
    (hv : v ∈ supplied (a.R j) e.oldCore e.periodic) :
    ‖seamField (run a U) j p ν e v - centre (a.R j) p ν‖ ≤ 88*((run a U).spacing j*a.R j) := by
  have h : rad v ≤ 50*a.R j := by
    have mem := (Finset.mem_filter.mp hv).1
    simp only [Concrete.square,Finset.mem_product,Finset.mem_Ico] at mem
    unfold rad
    omega
  exact (motion_upper s (seam_near s c he hv)
    (by exact_mod_cast h : (rad v:ℝ) ≤ 50*a.R j)).trans (mul_le_mul_of_nonneg_right
      (by norm_num) (mul_nonneg s.pos.le (Nat.cast_nonneg _)))

lemma middle_range (s : BandSize a j ((run a U).spacing j)) (c : a.Cold)
    (he : e ∈ (run a U).seams j p ν) (hv : deep (a.R j) v) :
    ‖seamField (run a U) j p ν e v - centre (a.R j) p ν‖ ≤ 9*((run a U).spacing j*a.R j) := by
  have hr : 0 < a.R j := by have := s.big; omega
  have h : rad v ≤ 5*a.R j := by have := hv.2; omega
  exact (motion_upper s (seam_near s c he (deep_mem hv hr))
    (by exact_mod_cast h : (rad v:ℝ) ≤ 5*a.R j)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg s.pos.le (Nat.cast_nonneg _)))

lemma path_lip {D : Patch} {b : ℝ} (hb : 0 ≤ b) (hw : hex w ≤ R)
    (step : ∀ u, hex u ≤ R → ∀ i, hex (u+eu i) ≤ R → ‖D (u+eu i)-D u‖ ≤ b) :
    ‖D w-D 0‖ ≤ hex w*b := by
  generalize e : hex w = n at hw ⊢
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases n with
    | zero =>
      have eq : w = 0 := by simp [hex,rad] at e; simp [Prod.ext_iff]; omega
      simp [eq]
    | succ n =>
      obtain ⟨i,hi⟩ := hd_step (p := w) (m := n) (by rwa [← hex_hd])
      rw [← hex_hd] at hi
      have near := ih _ (Nat.lt_succ_of_le hi) (w := w-eu i) rfl (by omega)
      have t := step (w-eu i) (by omega) i (by rw [sub_add_cancel]; omega)
      rw [sub_add_cancel] at t
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (D (w-eu i)) _).trans (add_le_add t
        (near.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hb)))

lemma supplied_close (s : BandSize a j ((run a U).spacing j)) (c : a.Cold)
    (ts : TestScale a) (he : e ∈ (run a U).seams j p ν) (hv : deep (a.R j) v)
    (hw : w ∈ supplied (a.R j) e.oldCore e.periodic)
    (near : ‖seamField (run a U) j p ν e w-seamField (run a U) j p ν e v‖ <
      1.4*(run a U).spacing j) : hex (w-v) ≤ 1 := by
  let l := (run a U).spacing j
  let T := motion (a.R j) l p ν
  let Y := seamField (run a U) j p ν e
  let d := fun u => Y (v+u)-T (v+u)
  have hl : 0 < l := s.pos
  have hR := s.big
  have e₁ : ‖Y v-T v‖ ≤ smallDisp (a.R j) l := seam_near s c he (deep_mem hv (by omega))
  have e₂ : ‖Y w-T w‖ ≤ smallDisp (a.R j) l := seam_near s c he hw
  have lo : 0.85*l*hex (w-v) ≤ ‖T w-T v‖ := by rw [motion_dist]; exact hex_lower hl _
  change ‖Y w-Y v‖ < 1.4*l at near
  have size : 100*hex (w-v) ≤ a.R j := by
    have t : l ≤ smallDisp (a.R j) l := s.unit
    unfold smallDisp at t e₁ e₂
    rw [norm_sub_rev] at e₂
    have b : l*(100*hex (w-v)) ≤ l*a.R j := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (T w) (Y w) (T v),
        norm_sub_le_norm_sub_add_norm_sub (Y w) (Y v) (T v)]
    exact_mod_cast (le_of_mul_le_mul_left b hl)
  have inc (u) (hu : hex u ≤ hex (w-v)) :
      v+u ∈ supplied (a.R j) e.oldCore e.periodic := by
    have g := (le_max_left (rad u) _).trans hu
    simp only [deep,rad] at g hv
    apply in_supplied <;> simp only [rad,Prod.fst_add,Prod.snd_add] <;> omega
  have lip := path_lip (D := d) (R := hex (w-v)) (by positivity : 0 ≤ l/1000) le_rfl
    (fun u hu i hi => by
      have b := seam_edge c he (inc u hu) i (by rw [add_assoc]; exact inc _ hi)
      have eq : T (v+u+eu i)-T (v+u) = basis l (angle (a.R j) p ν) i := by
        simp only [T,motion,basis,triPoint_add,map_add,add_sub_add_left_eq_sub,add_sub_cancel_left]
      unfold d
      rw [← add_assoc,sub_sub_sub_comm,eq]
      exact b.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hl.le ts.τ.2) (by norm_num)))
  unfold d at lip
  rw [add_sub_cancel,add_zero,sub_sub_sub_comm,norm_sub_rev] at lip
  by_contra! bad
  have e : (2:ℝ) ≤ hex (w-v) := by exact_mod_cast (by omega : 2 ≤ hex (w-v))
  linarith [mul_le_mul_of_nonneg_left e hl.le,
    (abs_le.mp (abs_norm_sub_norm_le (T w-T v) (Y w-Y v))).2]

end Orient.Swap
