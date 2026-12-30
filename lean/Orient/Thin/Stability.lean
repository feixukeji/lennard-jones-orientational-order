import Orient.Thin.Links

/-! Stability for the internal interaction of the rejected gas. This
estimate is independent of the small thinning radius and includes the
chemical potential and the half-weight of the self-images. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

variable {ι : Type*} {p : Period} {Y Z : Sites} {μ β : ℝ} {a : Plane}

def StableEnergy (w : Window) (B : ℝ) := ∀ {p : Period}, 4 < p.L → ∀ {μ : ℝ},
  μ ≤ w.hi → ∀ {Y : Sites}, OnTorus p Y → Y.Nonempty → ∃ a ∈ Y,
    p.action w.m w.n μ (conf (Y.erase a)) ≤ p.action w.m w.n μ (conf Y) + B

lemma action_remove (w : Window) (hp : 4 < p.L) (μ : ℝ)
    (hY : OnTorus p Y) (ha : a ∈ Y) :
    p.action w.m w.n μ (conf Y) =
      p.action w.m w.n μ (conf (Y.erase a)) + p.action w.m w.n μ (conf {a}) +
        wx w.m w.n (p.lift (conf (Y.erase a))) a := by
  have hs : OnTorus p {a} := by simpa [OnTorus] using hY _ ha
  have he := action_conf w hp μ hs (hY.mono (Finset.erase_subset a _)) (by simp)
  rw [Finset.singleton_union,Finset.insert_erase ha,Period.interaction,central_sum,
    sites_conf hs,Finset.sum_singleton,add_comm (p.action _ _ _ (conf {a}))] at he
  exact he

theorem stable_energy (w : Window) : ∃ B : ℝ, 0 < B ∧ StableEnergy w B := by
  have hn : 2 < w.n := by linarith [w.hn]
  obtain ⟨D,hD,hV,_⟩ := V_bounds hn w.hm
  obtain ⟨C,hC,hc⟩ := packing_field hn
  obtain ⟨t,ht,ht',hr⟩ := repulsion w
  let b := D * (C/t^4)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨2*b+|w.hi|,by positivity,fun {p} hp {μ} hm {Y} hY hy => ?_⟩
  by_cases hs : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → t ≤ d p y z
  · have hlow (Z : Sites) (hz : Z ⊆ Y) (a : Plane) :
        -b ≤ wx w.m w.n (p.lift (conf Z)) a := by
      have hsp := lift_spaced (p := p) (by linarith : t ≤ p.L) (conf Z)
        (fun x hx y hy => hs x (hz hx.1) y (hz hy.1))
      have h := hc ht ht' hsp a
      refine le_trans ?_ (Exp.inter_ge hn w.hm hV (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h))
      exact neg_le_neg (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal
        (by positivity) h) hD.le)
    obtain ⟨a,ha⟩ := hy
    have h1 : OnTorus p {a} := by simpa [OnTorus] using hY _ ha
    have h2 : p.action w.m w.n μ (conf {a}) =
        1/2 * wx w.m w.n (p.lift (conf {a})) a - μ := by
      rw [Period.action,p.energy_eq hn w.hm,Period.interaction,central_sum,sites_conf h1,
        Finset.sum_singleton,h1.central,ncard_coe_finset,Finset.card_singleton,Nat.cast_one,mul_one]
    refine ⟨a,ha,?_⟩
    rw [action_remove w hp μ hY ha,h2]
    linarith [hlow _ (Finset.erase_subset a Y) a,hlow _ (Finset.singleton_subset_iff.mpr ha) a,
      le_abs_self w.hi]
  push Not at hs
  obtain ⟨x,hx,y,hy,hne,hd⟩ := hs
  have hxy : (x,y) ∈ Y.offDiag := Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩
  obtain ⟨⟨u,v⟩,huv,hmin⟩ := Y.offDiag.exists_min_image (fun q => d p q.1 q.2) ⟨_,hxy⟩
  obtain ⟨hu,hv,he⟩ := Finset.mem_offDiag.mp huv
  have hd' : d p u v ≤ t := (hmin _ hxy).trans hd.le
  have hpos : 0 < d p u v := d_pos (hY _ hu) (hY _ hv) he
  have hsp := lift_spaced (p := p) (by linarith : d p u v ≤ p.L) (conf Y)
    fun a ha b hb hab => hmin (a,b) (Finset.mem_offDiag.mpr ⟨ha.1,hb.1,hab⟩)
  have h := cost_one w hr hp hm hpos hd' hu hv he hY hsp (by linarith)
  refine ⟨u,hu,?_⟩
  change p.action _ _ _ (conf (Y.erase u)) + 2 ≤ _ at h
  linarith [abs_nonneg w.hi]

lemma action_spectators (w : Window) (hp : 4 < p.L) (μ : ℝ)
    (hY : OnTorus p Y) (ha : a ∈ Y) (hZ : OnTorus p Z) (hd : Disjoint Y Z) :
    p.action w.m w.n μ (conf (Y ∪ Z)) =
      (p.action w.m w.n μ (conf Y) - p.action w.m w.n μ (conf (Y.erase a))) +
      p.action w.m w.n μ (conf (Y.erase a ∪ Z)) +
      ∑ z ∈ Z, fullSum w.m w.n p (a-z) := by
  have he := interaction_ins w (hY.mono (Finset.erase_subset a _)) (hY _ ha)
    (Finset.notMem_erase _ _) Z
  rw [Finset.insert_erase ha,field_eq hp (by linarith [w.hn]) w.hm,sites_conf hZ] at he
  rw [action_conf w hp μ hY hZ hd,action_conf w hp μ (hY.mono (Finset.erase_subset a _))
    hZ (hd.mono_left (Finset.erase_subset _ _)),he]
  ring

def gasWeight (w : Window) (β μ : ℝ) (p : Period) (y : ι → Plane) (B : Finset ι) :=
  p.weight w.m w.n β μ (conf (B.image y))

def link (w : Window) (β : ℝ) (p : Period) (y : ι → Plane) (i j : ι) :=
  interactionFactor w β p (y j) (y i)

theorem gas_stable [DecidableEq ι] {w : Window} {B : ℝ} {y : ι → Plane}
    (hs : StableEnergy w B) (hp : 4 < p.L) (hb : 0 ≤ β) (hm : μ ≤ w.hi)
    (hi : Function.Injective y) (hy : ∀ i, y i ∈ p.domain) (T : Finset ι) :
    Stable T (gasWeight w β μ p y) (link w β p y) (Real.exp (B*β)) := by
  have hd (A : Finset ι) : OnTorus p (A.image y) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hy _
  refine ⟨?_,(Real.exp_pos _).le,fun A _ ha => ?_⟩
  · have h0 : OnTorus p ∅ := by simp [OnTorus]
    rw [gasWeight,Finset.image_empty,p.weight_action,Period.action,
      p.energy_eq (by linarith [w.hn]) w.hm,Period.interaction,central_sum,sites_conf h0,h0.central]
    simp
  obtain ⟨a,ha,hcost⟩ := hs hp hm (hd A) (ha.image y)
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp ha
  let E := fun C => p.action w.m w.n μ (conf (C : Sites))
  let Δ := E (A.image y) - E ((A.image y).erase (y i))
  refine ⟨i,hi',Real.exp (-β * Δ),?_,fun C _ hc => ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    unfold Δ E
    linarith [mul_le_mul_of_nonneg_left hcost hb]
  have hdis : Disjoint (A.image y) (C.image y) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hz'
    exact Finset.disjoint_left.mp hc hj (hi e ▸ hk)
  have e := action_spectators w hp μ (hd A) (Finset.mem_image_of_mem y hi') (hd C) hdis
  rw [Finset.sum_image hi.injOn] at e
  simp only [gasWeight,Finset.image_union,Finset.image_erase hi,p.weight_action,link,
    interactionFactor,← Real.exp_sum,← Finset.mul_sum,← Real.exp_add]
  rw [e]
  unfold Δ E
  congr 1
  ring

end Orient.Thin.Cluster
