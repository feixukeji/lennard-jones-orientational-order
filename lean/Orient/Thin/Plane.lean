import Orient.Thin.FreeSmooth

/-! Canonical plane version. The limit is independent of the enclosing
ball and invariant under all Euclidean isometries, including reflections. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal ContDiff
namespace Orient.Thin

def freePart (w : Window) (β μ η : ℝ) (X : Sites) :=
  limUnder atTop (fun j => part w β μ η (growing j) (conf (wrapSet (growing j) X)))

def plane (w : Window) (β μ η : ℝ) (S : Config) :=
  if h : S.val.Finite then Real.log (freePart w β μ η h.toFinset).toReal else 0

def canonical (w : Window) (β μ η : ℝ) :=
  correction w β μ η (plane w β μ η)

lemma plane_conf (w : Window) (β μ η : ℝ) (X : Sites) :
    plane w β μ η (conf X) = Real.log (freePart w β μ η X).toReal := by
  change (if h : (X : Set Plane).Finite then Real.log (freePart _ _ _ _ h.toFinset).toReal
    else 0) = _
  rw [dite_eq_left X.finite_toSet,Finset.finite_toSet_toFinset]

lemma plane_empty (w : Window) (β μ η : ℝ) : plane w β μ η emp = 0 := by
  have he : conf ∅ = emp := Config.ext' (by simp [conf,emp])
  have ht : freePart w β μ η ∅ = 1 := by
    unfold freePart
    simp only [wrapSet,Finset.image_empty,he,part_empty]
    exact tendsto_const_nhds.limUnder_eq
  rw [← he,plane_conf,ht,ENNReal.toReal_one,Real.log_one]

lemma enclose (X : Sites) : ∃ R, Inside X 0 R := by
  obtain ⟨R,h⟩ := X.finite_toSet.isBounded.exists_norm_le
  exact ⟨R+3,fun x hx => by rw [dist_zero_right]; linarith [h x hx]⟩

lemma points_conf (X : Cloud) : points X = conf (X.image Prod.fst) :=
  Config.ext' (Finset.coe_image.symm)

lemma points_apart {η : ℝ} {X : Cloud} (hx : separated none η X) :
    Apart η (X.image Prod.fst) := by
  intro x hx' y hy hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact hx a ha b hb fun e => hne (congrArg _ e)

variable {w : Window} {β μ η M R : ℝ} {X : Sites} {k : ℕ} {x : Args k}

def Ready (w : Window) (β μ η M : ℝ) : Prop :=
  ∀ {p : Period}, 4 < p.L → Regime w p β μ η M

namespace Ready
variable (h : Ready w β μ η M)
include h

lemma base : Regime w (growing 0) β μ η M := h (by norm_num [growing])

lemma ball_limit (hi : Inside X 0 R) (hx : Apart η X) :
    Tendsto (fun j => part w β μ η (growing j) (conf (wrapSet (growing j) X))) atTop
      (𝓝 (ballPart w β μ η X 0 R)) := by
  have ht := ball_part_limit h.base.hη h.base.hb h hi hx (IsometryEquiv.refl Plane)
  have he : X.image (IsometryEquiv.refl Plane) = X := Finset.image_id
  rw [he] at ht
  exact ht

lemma freePart_eq (hi : Inside X 0 R) (hx : Apart η X) :
    freePart w β μ η X = ballPart w β μ η X 0 R := (h.ball_limit hi hx).limUnder_eq

lemma freePart_limit (hx : Apart η X) :
    Tendsto (fun j => part w β μ η (growing j) (conf (wrapSet (growing j) X))) atTop
      (𝓝 (freePart w β μ η X)) := by
  obtain ⟨R,hi⟩ := enclose X
  rw [h.freePart_eq hi hx]; exact h.ball_limit hi hx

lemma freePart_iso (hx : Apart η X) (f : Plane ≃ᵢ Plane) :
    freePart w β μ η (X.image f) = freePart w β μ η X := by
  obtain ⟨R,hi⟩ := enclose X
  rw [h.freePart_eq hi hx]
  exact (ball_part_limit h.base.hη h.base.hb h hi hx f).limUnder_eq

lemma freePart_bounds (hx : Apart η X) :
    1 ≤ freePart w β μ η X ∧ freePart w β μ η X ≤
      ex (X.card * ballVol η * Real.exp (-2*β)) := by
  obtain ⟨R,hi⟩ := enclose X
  refine ⟨ge_of_tendsto (h.freePart_limit hx) (Eventually.of_forall fun _ =>
    part_ge_one _ _ _ _ _ _),le_of_tendsto (h.freePart_limit hx) ?_⟩
  filter_upwards [grows.eventually (eventually_gt_atTop 4),
    grows.eventually (eventually_gt_atTop (4*R))] with j hj hR
  have hr := h (p := growing j) hj
  have hr' : Repels w η := by
    intro t ht ht' S hs a b hy hd hd'
    have h1 := hr.strong ht ht' hs hy hd hd'
    dsimp only at h1
    linarith [hr.hM]
  have hX := wrap_dom (growing j) X
  have hh : hard η (growing j) (sites (growing j) (conf (wrapSet (growing j) X))) ≠ 0 := by
    rw [sites_conf hX]; exact hard_wrap hr.hη hx hi hR
  have h1 := part_upper w hr' hj (by linarith [hr.hb] : 0 ≤ β) hr.hμ hr.hη
    (by linarith [hr.hs]) (fun _ hy => hX _ hy) hh
  rw [sites_conf hX,wrapSet,Finset.card_image_iff.mpr
    (((growing j).small_inj (ball_fit 0 hR)).mono hi.mem)] at h1
  exact h1

lemma freePart_finite (hx : Apart η X) : freePart w β μ η X ≠ ⊤ :=
  ne_top_of_le_ne_top (show ex _ ≠ ⊤ from ENNReal.ofReal_ne_top) (h.freePart_bounds hx).2

lemma freePart_pos (hx : Apart η X) : 0 < (freePart w β μ η X).toReal :=
  ENNReal.toReal_pos (one_pos.trans_le (h.freePart_bounds hx).1).ne' (h.freePart_finite hx)

lemma plane_smooth (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖) :
    ContDiffAt ℝ ∞ (fun y => Real.log (freePart w β μ η (population y)).toReal) x := by
  obtain ⟨R,hi⟩ := enclose (population x)
  have hs : x ∈ localSet η 0 R k := ⟨hx,fun i => hi _ (pop_mem x i)⟩
  have hb : 0 < β := by linarith [h.base.hb]
  have hd := (ballPart_smooth w hb h.base.hη μ 0 R k).contDiffAt
    ((local_open _ _ _ _).mem_nhds hs)
  refine ContDiffAt.log ?_ (h.freePart_pos (pop_apart hx)).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(local_open η 0 R k).eventually_mem hs] with y hy
  rw [h.freePart_eq (local_inside hy) (pop_apart hy.1)]

theorem plane_regular : PlaneRegular η (plane w β μ η) := by
  refine ⟨plane_empty _ _ _ _,fun X hx f => ?_,fun k x σ hx => ?_⟩
  · rw [points_conf,points_conf,plane_conf,plane_conf,
      show (X.image fun a => (f a.1,a.2)).image Prod.fst = (X.image Prod.fst).image f by
        rw [Finset.image_image,Finset.image_image]; rfl,h.freePart_iso (points_apart hx)]
  · have he (z : Args k) : points (Finset.univ.image fun i => (z i,σ i)) = conf (population z) := by
      rw [points_conf,Finset.image_image]; rfl
    simp_rw [he,plane_conf]
    exact (h.plane_smooth hx).of_le (by simp)

theorem plane_sector_limit (σ : Fin k → Bits) (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖)
    (A : Finset (Fin k)) :
    Tendsto (fun n => sector (some (growing n)) (canonical w β μ η) σ x A) atTop
      (𝓝 (sector none (canonical w β μ η) σ x A)) := by
  have ha : Apart η (A.image x) := by
    intro a ha b hb hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact hx _ _ fun h => hne (congrArg x h)
  have he : points (A.image fun i => (rep none (x i),σ i)) = conf (A.image x) := by
    rw [points_conf,Finset.image_image]; rfl
  have ht := (ENNReal.tendsto_toReal (h.freePart_finite ha)).comp (h.freePart_limit ha)
  have e (p : Period) : labelled p x A = conf (wrapSet p (A.image x)) := by
    rw [wrapSet,Finset.image_image]; rfl
  simp only [sector,canonical,correction,he,plane_conf,sector_points,e]
  exact (Real.continuousAt_log (h.freePart_pos ha).ne').tendsto.comp ht

end Ready
end Orient.Thin
