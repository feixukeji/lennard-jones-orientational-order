import Orient.Thin.FreeEnergy

noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {p q : Period} {X Y : Sites} {η : ℝ}

lemma image_erase {f : Plane → Plane} (hi : InjOn f X) {x} (hx : x ∈ X) :
    (X.erase x).image f = (X.image f).erase (f x) := by
  ext z
  rw [Finset.mem_image,Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    exact ⟨fun e => hne (hi hy hx e),y,hy,rfl⟩
  · rintro ⟨hne,y,hy,rfl⟩
    exact ⟨y,Finset.mem_erase.mpr ⟨fun e => hne (congrArg f e),hy⟩,rfl⟩

lemma priority_image {f : Plane → Plane} (hx : InjOn f X) (hy : InjOn f Y)
    (hd : ∀ x ∈ X, ∀ y ∈ Y, d p (f y) (f x) = d q y x) (η : ℝ) :
    priority η p (X.image f) (Y.image f) = priority η q X Y := by
  rw [priority,priority,Finset.card_image_iff.mpr hx,Finset.card_image_iff.mpr hy]
  generalize X.card + Y.card = n
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih =>
    rw [reject,reject,Finset.sum_image hx,Finset.sum_image hy]
    congr 1
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x h => ?_)
      (Finset.sum_congr rfl fun y h => ?_)
    · rw [← image_erase hx h]
      exact ih (hx.mono (Finset.erase_subset _ _)) hy fun _ ha => hd _ (Finset.mem_erase.mp ha).2
    · have e : accept η p (X.image f) (f y) = accept η q X y := by
        rw [accept,Finset.prod_image hx]
        refine Finset.prod_congr rfl fun x he => ?_
        rw [edge,edge,show sepDist (some p) (f y) (f x) = _ from hd x he y h]
      rw [e,← image_erase hy h,ih hx (hy.mono (Finset.erase_subset _ _))
        (fun _ ha _ hb => hd _ ha _ (Finset.mem_erase.mp hb).2)]

def freePriority (η : ℝ) (X Y : Sites) :=
  limUnder atTop (fun j => priority η (growing j) X Y)

lemma flat_eventually (X Y : Sites) :
    ∀ᶠ j in atTop, ∀ x ∈ X, ∀ y ∈ Y, d (growing j) y x = ‖y-x‖ := by
  refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => ?_
  filter_upwards [grows.eventually (eventually_gt_atTop (2*‖y-x‖))] with j hj
  simpa only [Period.shift_zero,add_zero] using
    (d_short (x := y) (y := x) (p := growing j) (v := 0) (by simp only [Period.shift_zero,add_zero]; linarith))

lemma priority_flat (η : ℝ) (hd : ∀ x ∈ X, ∀ y ∈ Y, d p y x = ‖y-x‖) :
    priority η p X Y = freePriority η X Y := by
  symm
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [flat_eventually X Y] with j hj
  have e := priority_image (p := p) (q := growing j) (X := X) (Y := Y)
    Function.injective_id.injOn Function.injective_id.injOn
    (fun x hx y hy => (hd x hx y hy).trans (hj x hx y hy).symm) η
  simpa using e

lemma priority_wrap (η : ℝ) (p : Period) (hx : InjOn p.fold X) (hy : InjOn p.fold Y) :
    priority η p (wrapSet p X) (wrapSet p Y) = priority η p X Y :=
  priority_image hx hy (fun _ _ _ _ => d_fold_both _ _ _) _

lemma freePriority_iso (η : ℝ) (f : Plane ≃ᵢ Plane) (X Y : Sites) :
    freePriority η (X.image f) (Y.image f) = freePriority η X Y := by
  obtain ⟨j,h1,h2⟩ := ((flat_eventually X Y).and (flat_eventually (X.image f) (Y.image f))).exists
  rw [← priority_flat η h2,← priority_flat η h1]
  refine priority_image f.injective.injOn f.injective.injOn ?_ _
  intro x hx y hy
  rw [h2 _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy),h1 _ hx _ hy,
    ← dist_eq_norm,← dist_eq_norm,f.dist_eq]

def freeMass (w : Window) (β μ η : ℝ) (X Y : Sites) :=
  ex (-β * (freeAction w.m w.n μ (X ∪ Y) - freeAction w.m w.n μ X)) *
    ENNReal.ofReal (freePriority η X Y)

lemma freeMass_iso (w : Window) (β μ η : ℝ) (f : Plane ≃ᵢ Plane) (X Y : Sites) :
    freeMass w β μ η (X.image f) (Y.image f) = freeMass w β μ η X Y := by
  simp only [freeMass,← Finset.image_union,freeAction_iso,freePriority_iso]

theorem siteMass_limit (w : Window) (β μ η : ℝ) (X Y : Sites) :
    Tendsto (fun j => siteMass w (growing j) β μ η (wrapSet (growing j) X)
      (wrapSet (growing j) Y)) atTop (𝓝 (freeMass w β μ η X Y)) := by
  have hn : 2 < w.n := by linarith [w.hn]
  have he := ((action_limit hn w.hm μ (X ∪ Y)).sub (action_limit hn w.hm μ X)).const_mul (-β)
  have ht := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (freePriority η X Y))
    (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp he))
      (Or.inr ENNReal.ofReal_ne_top)
  refine ht.congr' ?_
  filter_upwards [fit X,fit Y,flat_eventually X Y] with j hx hy hd
  rw [siteMass,priority_wrap η _ ((growing j).small_inj hx) ((growing j).small_inj hy),
    priority_flat η hd]
  simp only [ex,siteCost,wrapSet,Finset.image_union,Function.comp_apply]

end Orient.Thin
