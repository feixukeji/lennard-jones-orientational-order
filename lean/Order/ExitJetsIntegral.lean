import Order.ExitJetsHere

/-! Localize the entire difference as a germ before differentiating.
Both integrals then use the same fixed window, independently of the
period and of the number of exterior particles. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Jet.Exit
open Concrete

variable {a : Params} {U : Correction} {i j d : ℕ} {p : Period} {z : Plane}
  {C A B X Y : Cloud}

private def window (a : Params) (j : ℕ) (p : Period) (z : Plane) :=
  p.domain ∩ {w | Close p z (35*K₀ a*a.R j) w}

private lemma window_area (n : Numeric a) (sc : LocalScale a) (rate : RateScale a)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain) :
    volume.real (window a j p z) ≤ (a.R j:ℝ)^4 := by
  have k := zero_lt_one.trans_le (K_large a)
  have hr : 2 ≤ (a.R j:ℝ) := (show 2 ≤ a.β by linarith [n.big, n.cold]).trans (radius_ge n j)
  have big : 35*K₀ a*a.R j ≤ p.L :=
    (show 35*K₀ a*a.R j ≤ 48*K₀ a*a.R j by gcongr; norm_num).trans
      (period_bounds n sc hp).2.2.2.1
  refine (close_area hz (by positivity) big).trans ?_
  have price := rate.1.trans (rate.2.1.trans (radius_ge n j))
  have coeff : 121*((35*K₀ a)^2*Real.pi) ≤ (a.R j:ℝ)^2 := by
    linarith only [price, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (a.R j)),
      mul_nonneg (sq_nonneg (K₀ a)) Real.pi_pos.le]
  rw [mul_pow, mul_right_comm _ ((a.R j:ℝ)^2), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right coeff (sq_nonneg _)).trans_eq (by ring)

private lemma nearby (n : Numeric a) (sc : LocalScale a)
    (near : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) (moving : Bool) :
    ∀ᶠ u in 𝓝 (id : Map), ∀ x ∈ localMove p u moving A, Close p z (3*K₀ a*a.R j) x.1 := by
  have k := zero_lt_one.trans_le (K_large a)
  have r := zero_lt_one.trans_le (sc.1.trans (radius_ge n j))
  cases moving with
  | false =>
    exact .of_forall fun _ _ hx => (close_lift (near _ hx)).mono (by gcongr; norm_num)
  | true =>
    have small : ∀ᶠ u in 𝓝 (id : Map), ∀ x ∈ A, ‖u x.1-x.1‖ < K₀ a*a.R j := by
      refine A.eventually_all.mpr fun x _ => ?_
      have m : Continuous fun u : Map => ‖u x.1-x.1‖ :=
        ((continuous_apply x.1).sub continuous_const).norm
      exact m.continuousAt.eventually (gt_mem_nhds
        (show ‖id x.1-x.1‖ < K₀ a*a.R j by simpa using mul_pos k r))
    filter_upwards [small] with u hu
    intro x hx
    change x ∈ Run.move p u A at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, eq⟩ := wrap_lift p (u y.1)
    have step : Close p y.1 (K₀ a*a.R j) (p.wrap (u y.1)) :=
      ⟨v, by rw [← eq]; exact (hu y hy).le⟩
    exact (close_triangle (close_lift (near _ hy)) step).mono (by linarith)

private lemma moved_valid (v : a.Valid) (sep : separated p a.η (C ∪ A))
    (dis : Disjoint C A) (dom : ∀ x ∈ A, x.1 ∈ p.domain) (moving : Bool) :
    ∀ᶠ u in 𝓝 (id : Map),
      separated p a.η (Run.move p u C ∪ localMove p u moving A) ∧
      ∀ x ∈ Run.move p u C ∪ localMove p u moving A, x.1 ∈ p.domain := by
  cases moving with
  | false =>
    filter_upwards [mixed_near v.2.2.1 sep dis dom] with u h
    exact ⟨h.2.1, fun x hx => (Finset.mem_union.mp hx).elim (moved_domain p C u x) (dom x)⟩
  | true =>
    filter_upwards [separation_near v.2.2.1 sep] with u h
    change separated p a.η (Run.move p u C ∪ Run.move p u A) ∧
      ∀ x ∈ Run.move p u C ∪ Run.move p u A, x.1 ∈ p.domain
    rw [← show Run.move p u (C ∪ A) = Run.move p u C ∪ Run.move p u A from Finset.image_union ..]
    exact ⟨h.2, moved_domain p (C ∪ A) u⟩

private lemma localize (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (sp : (run a U).Spaced j) (ij : i ≤ j)
    (sx : separated p a.η X) (sy : separated p a.η Y)
    (dx : ∀ x ∈ X, x.1 ∈ p.domain) (dy : ∀ x ∈ Y, x.1 ∈ p.domain)
    (change : LocalChange p z (3*K₀ a*a.R j) X Y) :
    (run a U).exitRate i p X - (run a U).exitRate i p Y =
      ((∫ w in window a j p z, intensity a U i p X w) -
        (∫ w in window a j p z, intensity a U i p Y w)) / (a.R i:ℝ)^2 := by
  let S := {w | Close p z (35*K₀ a*a.R j) w}
  let g := fun w => intensity a U i p X w - intensity a U i p Y w
  have r : 1 ≤ (a.R i:ℝ) := sc.1.trans (radius_ge n i)
  have le : (a.R i:ℝ) ≤ a.R j := by
    have base : 0 < a.B := by have := n.base; omega
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right base ij))
  have off : g = S.indicator g := by
    funext w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
    rw [indicator_of_notMem hw]
    have ag : Agree p w (reach a i) X Y := change.outside fun h => hw (h.mono (by
      unfold reach
      linarith only [mul_le_mul_of_nonneg_left le (zero_le_one.trans (K_large a))]))
    have loc := prelim_local s r (spacing_range v sp ij) ag sx sy dx dy
    simp only [g, intensity, loc, sub_self]
  have ix := intensity_int (U := U) (i := i) (p := p) (X := X) v c
  have iy := intensity_int (U := U) (i := i) (p := p) (X := Y) v c
  have sub : window a j p z ⊆ p.domain := inter_subset_left
  change (∫ w in p.domain, intensity a U i p X w)/(a.R i:ℝ)^2 -
    (∫ w in p.domain, intensity a U i p Y w)/(a.R i:ℝ)^2 = _
  rw [← sub_div, ← integral_sub ix iy, ← integral_sub (ix.mono_set sub) (iy.mono_set sub)]
  change (∫ w in p.domain, g w) / _ = (∫ w in window a j p z, g w) / _
  conv_lhs => rw [off, setIntegral_indicator (close_meas ..)]
  rfl

private lemma integral_bound {D : Set Plane} {f : Plane → Fun} {K M : ℝ}
    (fin : volume D < ⊤) (area : volume.real D ≤ M) (nn : 0 ≤ K)
    (m : Slices f) (dom : Dom X 8 f K) :
    Bound X 8 (fun u => ∫ w in D, f w u) (K*M) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr fin.ne
  apply Words.bound
  intro ops len mem
  obtain ⟨_, eq, smooth⟩ := integral_partials (μ := volume.restrict D)
    (Z := fun u => ∫ w in D, f w u) m (EventuallyEq.refl _ _) dom ops len mem
  refine ⟨?_, smooth⟩
  rw [eq.eq_of_nhds, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := K) fin ?_).trans
    (mul_le_mul_of_nonneg_left area nn)
  intro w _
  rw [Real.norm_eq_abs]
  exact (dom ops len mem).1.self_of_nhds w

private lemma window_bound (n : Numeric a) (v : a.Valid) (c : a.Cold)
    (sc : LocalScale a) (rate : RateScale a) (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (jets : preliminaryJets a U j d p) (ij : i ≤ j)
    (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A) (dom : ∀ x ∈ A, x.1 ∈ p.domain)
    (moving : Bool) (X : Cloud) :
    Bound X 8 (fun u => ∫ w in window a j p z,
      intensity a U i p (Run.move p u C ∪ localMove p u moving A) w)
      ((a.R j:ℝ)^(intensityDegree d+4)) := by
  let D := window a j p z
  let Y := fun u => Run.move p u C ∪ localMove p u moving A
  let f (w : Plane) : Fun := fun u => intensity a U i p (Y u) w
  let K := (a.R j:ℝ)^(intensityDegree d)
  have fin : volume D < ⊤ := (measure_mono inter_subset_left).trans_lt (domain_finite p)
  have m : Slices f := by
    refine .of_forall fun u => ?_
    have q := prelim_meas a (run a U).spacing i p (Y u)
    exact (measurable_const.mul q).div (measurable_const.add q)
  have dom' : Dom X 8 f K := dom_of_here
    (uniform_here (F := fun w T => intensity a U i p T w) v.2.2.1 sep dis dom
      (intensity_here n v c rate jets ij) moving)
  rw [pow_add]
  exact integral_bound fin (window_area n sc rate hp hz) (pow_nonneg (Nat.cast_nonneg _) _) m dom'

def exitDegree (d : ℕ) := 8+((intensityDegree d+4+1)+0)

theorem difference (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (jets : preliminaryJets a U j d p) (ij : i ≤ j)
    (sa : separated p a.η (C ∪ A)) (sb : separated p a.η (C ∪ B))
    (da : Disjoint C A) (db : Disjoint C B)
    (ma : ∀ x ∈ A, x.1 ∈ p.domain) (mb : ∀ x ∈ B, x.1 ∈ p.domain)
    (na : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j)
    (nb : ∀ x ∈ B, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) (moving : Bool) (X : Cloud) :
    Bound X 8 (fun u => (run a U).exitRate i p (Run.move p u C ∪ A) -
      (run a U).exitRate i p (Run.move p u C ∪ localMove p u moving B))
      ((a.R j:ℝ)^(exitDegree d)) := by
  have hr : 2 ≤ (a.R j:ℝ) := (show 2 ≤ a.β by linarith [n.big, n.cold]).trans (radius_ge n j)
  have ha := window_bound n v c sc rate hp hz jets ij sa da ma false X
  have hb := window_bound n v c sc rate hp hz jets ij sb db mb moving X
  have div : Bound X 8 (fun _ => ((a.R i:ℝ)^2)⁻¹) ((a.R j:ℝ)^0) := by
    refine (fixed_bound X _ 8).weaken ?_
    rw [pow_zero, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (sc.1.trans (radius_ge n i)))
  refine (product_power hr (sub_power hr ha hb) div).congr ?_
  filter_upwards [moved_valid v sa da ma false, moved_valid v sb db mb moving,
    nearby n sc na false, nearby n sc nb moving] with u va vb ca cb
  have eq := localize n v c s sc sp ij va.1 vb.1 va.2 vb.2
    (LocalChange.union (Run.move p u C) ca cb)
  rw [div_eq_mul_inv] at eq
  exact eq.symm

end Orient.Swap.Jet.Exit
