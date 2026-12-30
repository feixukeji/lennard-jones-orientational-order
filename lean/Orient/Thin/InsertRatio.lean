import Orient.Thin.Remove

/-! The first deletion operation. Compare on the event where the deleted
particle has no nearby rejections. The complementary event and the
attractive tail are paid for by the same exponential moment. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {w : Window} {p : Period} {β μ η M : ℝ} {X Y : Sites} {a : Plane}

lemma far_ratio (w : Window) (hp : 4 < p.L) (hη : 0 < η) (hη' : η ≤ 1/2)
    (β μ : ℝ) (hX : OnTorus p X) (ha : a ∈ p.domain) (hx : a ∉ X)
    (hY : Admissible p (insert a X) Y) (hfar : ∀ y ∈ Y, 1 ≤ d p a y) :
    siteMass w p β μ η (insert a X) Y =
      ex (-β * wx w.m w.n (p.lift (conf Y)) a) * siteMass w p β μ η X Y := by
  have hd := hY.2.mono_left (Finset.subset_insert a X)
  have he : siteCost w p μ (insert a X) Y = wx w.m w.n (p.lift (conf Y)) a + siteCost w p μ X Y := by
    rw [siteCost,siteCost, action_conf w hp μ (hX.ins ha) hY.1 hY.2,action_conf w hp μ hX hY.1 hd,
      interaction_ins w hX ha hx]
    ring
  have hf (y) (hy : y ∈ Y) : edge η p y a = 1 := by
    rw [edge_symm]
    exact edge_far hη (by linarith [hfar y hy])
  rw [siteMass,siteMass,priority_distant η p hx hf,he,mul_add,ex_add,mul_assoc]

lemma far_nonpos (w : Window) (hp : 4 < p.L) (hY : OnTorus p Y)
    (hfar : ∀ y ∈ Y, 1 ≤ d p a y) : wx w.m w.n (p.lift (conf Y)) a ≤ 0 := by
  have hn : 2 < w.n := by linarith [w.hn]
  rw [field_eq hp hn w.hm,sites_conf hY]
  exact Finset.sum_nonpos fun y hy => tsum_nonpos fun v =>
    Exp.V_nonpos hn w.hm ((hfar y hy).trans (d_le p a y v))

private lemma log_ratio {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (h : 2*u ≤ Real.exp t * (u+v)) :
    Real.log u - Real.log v ≤ 4*t := by
  have h1 := h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_bound_div_one_sub_of_interval ht (by linarith)) (by positivity))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by linarith)] at h1
  have h2 : u*(1-2*t) ≤ v := by linarith
  have h3 : 1 ≤ (1-2*t)*(1+4*t) := by nlinarith
  have h4 : u ≤ v * Real.exp (4*t) := by
    calc u ≤ u * ((1-2*t)*(1+4*t)) := le_mul_of_one_le_right hu.le h3
      _ = u*(1-2*t)*(1+4*t) := by ring
      _ ≤ v * (1+4*t) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4*t)]) hv.le
  rw [sub_le_iff_le_add',Real.log_le_iff_le_exp hu,Real.exp_add,Real.exp_log hv]
  exact h4

namespace Regime
variable (h : Regime w p β μ η M)
include h

private lemma compare_point (hX : OnTorus p X) (ha : a ∈ p.domain) (hx : a ∉ X)
    (hY : Admissible p (insert a X) Y) {g : Plane → ℝ} (hg : FieldTest w p β (M*β) a g) :
    let f := siteMass w p β μ η X Y
    let f' := siteMass w p β μ η (insert a X) Y
    let u := mult p (fun y => 1 + g y) (conf Y)
    2 * max f f' ≤ u * f + u * f' := by
  intro f f' u
  by_cases hf : ∀ y ∈ Y, 1 ≤ d p a y
  · have e : f' = ex (-β * wx w.m w.n (p.lift (conf Y)) a) * f :=
      far_ratio w h.hp h.hη h.hs β μ hX ha hx hY hf
    have h1 : 1 ≤ ex (-β * wx w.m w.n (p.lift (conf Y)) a) := by
      rw [← ex_zero]
      exact ex_mono (mul_nonneg_of_nonpos_of_nonpos (by linarith [h.hb])
        (far_nonpos w h.hp hY.1 hf))
    have hl : f ≤ f' := e.symm ▸ le_mul_of_one_le_left zero_le h1
    rw [max_eq_right hl,two_mul]
    exact add_le_add (e.le.trans (mul_le_mul_left (hg.mult_field h.hp _) _))
      (le_mul_of_one_le_left zero_le (hg.one_le _))
  · push Not at hf
    obtain ⟨y,hy,hd⟩ := hf
    have he : 2 ≤ u := hg.two_le (by rw [sites_conf hY.1]; exact hy) hd
    refine (mul_le_mul_left he _).trans ?_
    exact (mul_le_mul_right (max_le le_self_add le_add_self) u).trans (by rw [mul_add])

lemma part_finite (hX : OnTorus p X) (hh : hard η p X ≠ 0) :
    part w β μ η p (conf X) ≠ ⊤ := by
  have hs : (conf X).val ⊆ p.domain := fun _ h => hX _ h
  have hr : Repels w η := fun {t} ht he {S} hs {x y} hy hd hd' => by
    have h1 := h.strong ht he hs hy hd hd'
    dsimp only at h1
    linarith [h.hM]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (part_upper w hr h.hp
    (by linarith [h.hb]) h.hμ h.hη (by linarith [h.hs]) hs (by rw [sites_conf hX]; exact hh))

theorem insert_log (hβ : 4 ≤ β) (hX : OnTorus p X) (ha : a ∈ p.domain) (hx : a ∉ X)
    (hh : hard η p (insert a X) ≠ 0) :
    |Real.log (part w β μ η p (conf (insert a X))).toReal -
      Real.log (part w β μ η p (conf X)).toReal| ≤ 4 * Real.exp (-β) := by
  have hh0 : hard η p X ≠ 0 := fun e => hh (by rw [hard_insert η p hx,e,mul_zero])
  obtain ⟨g,hg⟩ := h.tests a
  let F := integrand w β μ η p (conf X)
  let G := integrand w β μ η p (conf (insert a X))
  let u := mult p (fun y => 1 + g y)
  let P := mQ p.domain
  let Z := part w β μ η p (conf X)
  let Z' := part w β μ η p (conf (insert a X))
  let t := Real.exp (-β)
  have mF : Measurable F := integrand_meas _ _ _ _ _ _
  have mG : Measurable G := integrand_meas _ _ _ _ _ _
  have mu : Measurable u := mult_meas _ (measurable_const.add hg.meas)
    (fun _ => add_nonneg zero_le_one (hg.nonneg _))
  have hstep : ∀ᵐ T ∂P, 2 * max (F T) (G T) ≤ u T * F T + u T * G T := by
    filter_upwards [ae_inside p,ae_sites_disjoint p (conf (insert a X))] with T ht hd
    rw [sites_conf (hX.ins ha)] at hd
    have hY : Admissible p (insert a X) (sites p T) :=
      ⟨fun y hy => (mem_sites.mp hy).2,hd.symm⟩
    have he := h.compare_point hX ha hx hY hg
    dsimp only at he
    rw [← integrand_conf w β μ η hX hY.1,← integrand_conf w β μ η (hX.ins ha) hY.1,
      conf_sites ht] at he
    exact he
  have hcomp : 2 * max Z Z' ≤ ex t * (Z + Z') := by
    have huF : Measurable fun T => u T * F T := mu.mul mF
    have hm : max Z Z' ≤ ∫⁻ T, max (F T) (G T) ∂P :=
      max_le (lintegral_mono fun _ => le_max_left _ _) (lintegral_mono fun _ => le_max_right _ _)
    refine (mul_le_mul_right hm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine (lintegral_mono_ae hstep).trans ?_
    rw [lintegral_add_left huF,mul_add]
    exact add_le_add (h.field_moment hX hh0 hg) (h.field_moment (hX.ins ha) hh hg)
  have hz := h.part_finite hX hh0
  have hz' := h.part_finite (hX.ins ha) hh
  have h1 : 0 < Z.toReal := ENNReal.toReal_pos (one_pos.trans_le (part_ge_one _ _ _ _ _ _)).ne' hz
  have h2 : 0 < Z'.toReal := ENNReal.toReal_pos (one_pos.trans_le (part_ge_one _ _ _ _ _ _)).ne' hz'
  have hc : 2 * max Z.toReal Z'.toReal ≤ Real.exp t * (Z.toReal + Z'.toReal) := by
    have h3 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (show ex t ≠ ⊤ from ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨hz,hz'⟩)) hcomp
    rw [ex,ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_add hz hz'] at h3
    have hmax : max Z.toReal Z'.toReal ≤ (max Z Z').toReal := by
      have hne : max Z Z' ≠ ⊤ := (max_lt hz.lt_top hz'.lt_top).ne
      exact max_le (ENNReal.toReal_mono hne (le_max_left _ _))
        (ENNReal.toReal_mono hne (le_max_right _ _))
    linarith
  have ht : t ≤ 1/4 := by
    unfold t
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp β])
  refine abs_sub_le_iff.mpr ⟨log_ratio h2 h1 (Real.exp_pos _).le ht ?_,
    log_ratio h1 h2 (Real.exp_pos _).le ht ?_⟩
  · change 2 * Z'.toReal ≤ Real.exp t * (Z'.toReal + Z.toReal)
    rw [add_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hc
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hc

end Regime

lemma d_fold_both (p : Period) (x y : Plane) : d p (p.fold x) (p.fold y) = d p x y := by
  rw [d_fold,d_symm,d_fold,d_symm]

lemma hard_labels {k : ℕ} {x : Fin k → Plane} (hη : 0 < η)
    (hx : x ∈ sectorSet η p k) (A : Finset (Fin k)) :
    hard η p (A.image (p.fold ∘ x)) ≠ 0 := by
  apply ne_of_gt
  apply hard_pos hη
  intro a ha b hb hab
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  simp only [Function.comp_apply,d_fold_both]
  exact hx i j (by rintro rfl; contradiction)

theorem Regime.deletion_bound (h : Regime w p β μ η M) (hβ : 4 ≤ β)
    {k : ℕ} {x : Fin k → Plane} (hx : x ∈ sectorSet η p k)
    (V : Config → ℝ) (σ : Fin k → Bits) (A : Finset (Fin k)) (i : Fin k) :
    |mixed [(i,none)] (sector (some p) (correction w β μ η V) σ) x A| ≤
      4 * Real.exp (-β) := by
  simp only [mixed]
  by_cases hi : i ∈ A
  · let X := (A.erase i).image (p.fold ∘ x)
    have hm : OnTorus p X := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact p.fold_mem _
    have hj := (separated_nearby h.hη hx).self_of_nhds
    have hne : p.fold (x i) ∉ X := by
      intro he
      obtain ⟨j,hj',e⟩ := Finset.mem_image.mp he
      exact (Finset.mem_erase.mp hj').1 (hj e)
    have he : insert (p.fold (x i)) X = A.image (p.fold ∘ x) := by
      unfold X
      rw [Finset.image_erase hj]; exact Finset.insert_erase (Finset.mem_image_of_mem _ hi)
    have hb := h.insert_log hβ hm (p.fold_mem (x i)) hne
      (by rw [he]; exact hard_labels h.hη hx A)
    rw [he] at hb
    simp only [sector,correction,sector_points]
    exact hb
  rw [Finset.erase_eq_of_notMem hi,sub_self,abs_zero]
  positivity

end Orient.Thin
