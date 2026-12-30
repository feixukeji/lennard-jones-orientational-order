import Orient.Swap.Loc.Hard

/-! Reduce the remaining disc construction to embedding and star geometry.
The actual weight is computed from one such completion by uniqueness. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {A B : Cloud}
  {F Y : Patch} {l : ℕ → ℝ}

lemma old_view (pos : 0 < old a l j p ν B) :
    ∃ F ∈ completions a j p ν B true, centreTerm a l j p ν.2.1 B ν.2.2 ν.1 ν.1 F ≠ 0 := by
  by_contra! e
  have eq : weight a l j p ν B true = 0 := by
    change frozenWeight a l j p ν.2.1 B ν.2.2 ν.1 ν.1 = 0
    rw [frozenWeight]
    exact (congrArg (max (0:ℝ)) ((tsum_congr
      (fun x : completions a j p ν B true => e x.val x.property)).trans tsum_zero)).trans
        (max_self _)
  simp [old,eq] at pos

lemma cap_band (s : TestScale a) (hr : 1 ≤ (a.R j:ℝ))
    (hl : l j ∈ Ioc (0:ℝ) (Gen.spacing a.w.m a.w.n))
    (g : F ∈ completions a j p ν B true)
    (h : centreTerm a l j p ν.2.1 B ν.2.2 ν.1 ν.1 F ≠ 0)
    (f : Y ∈ completions a j p ν A false) (w : Lattice) (hw : w ∈ band a j) :
    cap (K₀ a*a.R j) ‖Y w-ν.1‖ = 1 := by
  have rp := zero_lt_one.trans_le hr
  have kp := zero_lt_one.trans_le (K_large a)
  have hp := mul_pos kp rp
  have lp := hl.1
  have b : Gen.spacing a.w.m a.w.n ≤ K₀ a := by unfold K₀; linarith [hl.2]
  have t : ‖ν.1-centre (a.R j) p ν‖ ≤ 2*a.R j := (term_range s hr ⟨hl.1,hl.2.trans b⟩ h).1
  have mem : w ∈ patch (a.R j) true := by
    obtain ⟨le,hi⟩ := hw
    exact in_patch (by omega) (by omega)
  have reg := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have z := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul reg))) w (in_extended mem)
  have cp := s.small.1
  let T := motion (a.R j) (l j) p ν
  have d : ‖F w-T w‖ ≤ 2*(a.R j:ℝ) := by
    refine (cap_support (by positivity) z).trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity) s.small.2).trans ?_) (by norm_num))
    exact (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have radle : (rad w:ℝ) ≤ 6*a.R j := by
    have e := hw.2
    exact_mod_cast (by omega : rad w ≤ 6*a.R j)
  have td : ‖T w-centre (a.R j) p ν‖ ≤ 2*Gen.spacing a.w.m a.w.n*(6*a.R j) := by
    unfold T
    rw [motion,add_sub_cancel_left,LinearIsometryEquiv.norm_map]
    exact (tri_radius _ lp w).trans (mul_le_mul (by gcongr; exact hl.2) radle (by positivity)
      (by linarith [hl.2]))
  rw [f.2.2.2.2.2.1 w hw,← g.2.2.2.2.2.1 w hw]
  have y : ‖F w-ν.1‖ ≤ K₀ a*a.R j := by
    unfold K₀
    rw [norm_sub_rev] at t
    linarith [norm_sub_le_norm_sub_add_norm_sub (F w) (T w) ν.1,
      norm_sub_le_norm_sub_add_norm_sub (T w) (centre (a.R j) p ν) ν.1,
      mul_nonneg (lp.le.trans hl.2) rp.le]
  exact step_one ((one_le_div (by linarith : 0 < 2*(K₀ a*a.R j)-K₀ a*a.R j)).mpr (by linarith))

def EmbeddedFill (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel)
    (F : Patch) :=
  ∃ (m : ℕ) (x : Fin m → Plane), m ≤ (a.R j)^3 ∧
    ∀ y, (∀ i, y i ∈ Metric.ball (x i) (((a.R j:ℝ)^10)⁻¹)) →
      ∃ Y ∈ completions a j p ν (zeroCloud y) false,
        (∀ w ∈ patch (a.R j) false, Concrete.star (support p (ν.2.1 ∪ zeroCloud y))
          (l j) (a.τ/10) (a.τ/8) 1.3 (Y w) (fun i => Y (w+eu i)) = 1) ∧
        ∀ w, rad w ≤ 5*a.R j+a.R j/2 →
          ‖Y w - fillPatch (a.R j) (motion (a.R j) (l j) p ν) F w‖ ≤ 1/(a.R j:ℝ)^2

theorem embedded_discs (rs : RefillScale a) (n : Numeric a) (v : a.Valid) (ts : TestScale a)
    (sc : TaperScale a) (s : SpokeScale a) (sw : SpokeScale (wider a))
    (sp : (run a U).Spaced j) (gap : 4*a.η ≤ (run a U).spacing j) (hL : a.η ≤ p.L)
    (geom : ∀ B F, F ∈ completions a j p ν B true →
      centreTerm a (run a U).spacing j p ν.2.1 B ν.2.2 ν.1 ν.1 F ≠ 0 →
      EmbeddedFill a (run a U).spacing j p ν F) :
    DiscGeometry (run a U) j p ν := by
  let r := run a U
  rintro ⟨B,hB⟩
  obtain ⟨F,g,h⟩ := old_view (a := a) (j := j) (p := p) (ν := ν)
    (B := B) (l := r.spacing) hB
  obtain ⟨m,x,hm,test⟩ := geom B F g h
  refine ⟨m,x,hm,fun y hy => ?_⟩
  obtain ⟨Y,f,stars,pert⟩ := test y hy
  have hl := spacing_range v sp (le_refl j)
  have b : r.spacing j ≤ Gen.spacing a.w.m a.w.n :=
    Exp.ell_le (Concrete.hn a.w) a.w.hm (v.2.2.2.1.le.trans (sp.1 j le_rfl).1.1)
  have e : refillTerm a r.spacing j p ν (zeroCloud y) Y = 1 := by
    unfold refillTerm
    dsimp only
    rw [Finset.prod_eq_one (fun w hw => cap_band ts (rs.one n j) ⟨hl.1,b⟩ g h f w
      (Finset.mem_filter.mp hw).2),Finset.prod_eq_one stars,one_mul,one_mul]
  have off := e.trans_ne one_ne_zero
  have hr := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one n j))
  have reg : regularity a j F (motion (a.R j) (r.spacing j) p ν) ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul h)
  exact ⟨(refill_eq s v hr hl f off).trans e,refill_hard v ts gap f off,
    walls_of_chart rs n v sw sp hL f off (refill_room rs n v ts sc reg pert)⟩

end Orient.Swap
