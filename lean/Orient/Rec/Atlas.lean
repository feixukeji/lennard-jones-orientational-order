import Order.AtlasFields

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Concrete.Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

lemma lift_spec (hx : r.admissible j p X) {x} (h : x ∈ X.image Prod.fst) (z : Plane) :
    p.wrap (liftAt p z x) = x ∧ liftAt p z x ∈ support p X := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  have hd := (hx.2.2.2.1 a ha).1
  unfold liftAt
  dsimp only
  rw [sub_eq_add_neg,← p.shift_neg]
  exact ⟨p.wrap_shift hd _,mem_iUnion₂.mpr ⟨a.1,⟨⟨a,ha,rfl⟩,hd⟩,_,add_comm _ _⟩⟩

lemma candidate_pos {i : Lattice} {z : Plane} (h : (i,z) ∈ candidates r j p X Q) :
    z ∈ (X.image Prod.fst).image (liftAt p (ctr p Q)) := by
  unfold candidates at h
  dsimp only at h
  split at h <;> obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h <;>
    exact (Prod.mk.inj he).2 ▸ (Finset.mem_filter.mp hx).1

lemma gauge_add (p : Period) (x y : Plane) :
    gauge p (x+y) ≤ gauge p x + gauge p y := by
  have e := p.uv_sub (x+y) y
  rw [add_sub_cancel_right] at e
  change max |p.u _| |p.v _| ≤ max |p.u _| |p.v _| + max |p.u _| |p.v _|
  rw [show p.u (x+y) = p.u x + p.u y by linarith [e.1],
    show p.v (x+y) = p.v x + p.v y by linarith [e.2]]
  exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

lemma candidate_margin (hx : r.admissible j p X) (hp : prec r.a ≤ 1/1000)
    (pr : Predictions r j p X) (reg : Regular r j p X Q)
    {x : Plane} (hm : x ∈ support p X)
    (hi : gauge p (x-ctr p Q) ≤ (p.L/2^Q.1)/2) :
    let S := support p X
    let d := prediction r j p Q X
    let v := atlas r j p Q X
    let u := side (r.a.M j) Q
    x ∈ localSet p Q S ∧
    gauge p ((rotP (d.2*prec r.a)).symm (triPoint 1 (v x)-predict r.a u d 0)) ≤ 0.5625*u := by
  intro S d v u
  have hh : x ∈ localSet p Q S := by
    refine ⟨hm,hi.trans ?_⟩
    rw [show 3*p.L/2^Q.1 = 3*(p.L/2^Q.1) by ring]
    linarith [div_pos p.pos (show (0:ℝ) < 2^Q.1 by positivity)]
  refine ⟨hh,?_⟩
  let R := rotP (d.2*prec r.a)
  let a := (r.spacing j)⁻¹ • (x-ctr p Q)
  let e := triPoint 1 (v x) - predict r.a u d a
  have he : ‖e‖ ≤ 10*prec r.a*u := (prediction_ok pr reg ⟨x,hh⟩).2.2.1 x hh
  have eq : triPoint 1 (v x) - predict r.a u d 0 = e + R a := by
    unfold e predict R
    rw [map_zero,add_zero]
    abel
  rw [eq,map_add,LinearIsometryEquiv.symm_apply_apply]
  refine (gauge_add _ _ _).trans (add_le_add (gauge_bound _ _) le_rfl |>.trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  have ga : gauge p a ≤ u/2 := by
    have hl := spacing_pos hx
    unfold a
    rw [gauge_smul p (inv_pos.mpr hl).le,inv_mul_le_iff₀ hl]
    have E : u*r.spacing j = p.L/2^Q.1 := side_eq hx.1 Q
    linarith
  have hu : 0 ≤ u := by unfold u side; positivity
  linarith [mul_le_mul_of_nonneg_right hp hu]

lemma covers (hx : r.admissible j p X) (hd : 0 < r.a.deepFactor)
    (hp : prec r.a ≤ 1/1000) (pr : Predictions r j p X) :
    Covers p (entries r j p X) (X.image Prod.fst) := by
  unfold Covers
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨Q,_,hq⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨⟨i,z⟩,hz,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (candidate_pos hz)
    exact (lift_spec hx hy (ctr p Q)).1.symm ▸ hy
  intro h
  have hx' : x ∈ p.domain := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (hx.2.2.2.1 a ha).1
  obtain ⟨l,hl⟩ := covering_leaf hd hx' (r.a.M j) (fixed r j p X)
  let Q := addr p x l
  let z := liftAt p (ctr p Q) x
  obtain ⟨hw,hm⟩ := lift_spec hx h (ctr p Q)
  have hz := Finset.mem_image_of_mem (liftAt p (ctr p Q)) h
  have ht : ∃ i, (i,z) ∈ candidates r j p X Q := by
    unfold candidates
    dsimp only
    split
    · refine ⟨_,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩,rfl⟩⟩
      unfold z
      rw [hw]
      exact addr_idx hx' l
    next e =>
      have hu : gauge p (z-ctr p Q) ≤ (p.L/2^Q.1)/2 := by
        have w := nearest p x (ctr p Q) 0
        rw [p.shift_zero,add_zero] at w
        exact w.trans (inside_addr hx' l)
      refine ⟨_,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
        ⟨hz,candidate_margin hx hp pr (Q := Q) ⟨hl,le_of_not_gt e⟩ hm hu⟩,rfl⟩⟩
  obtain ⟨i,hi⟩ := ht
  exact Finset.mem_image.mpr ⟨_,Finset.mem_biUnion.mpr ⟨Q,hl,Finset.mem_image_of_mem _ hi⟩,hw⟩

lemma unique_small (hx : r.admissible j p X) (h₀ : 0 < prec r.a) (hp : 2*prec r.a < r.a.η)
    {i : Lattice} {x y : Plane} (a : (i,x) ∈ candidates r j p X Q)
    (b : (i,y) ∈ candidates r j p X Q)
    (h : round (prec r.a) (x-ctr p Q) = round (prec r.a) (y-ctr p Q)) : x = y := by
  have e := norm_sq_lt_of_cellIdx_eq h₀ (u := x-ctr p Q) (v := y-ctr p Q) h
  rw [sub_sub_sub_cancel_right] at e
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (candidate_pos a)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (candidate_pos b)
  by_contra ne
  have t := Rec.apart_image hx.2.2.2.2 z hz w hw (fun eq => ne (by rw [eq]))
  change r.a.η < sepDist p z w at t
  have g := p.sep_le_norm (liftAt p (ctr p Q) z) (liftAt p (ctr p Q) w)
  rw [← p.sep_wrap,(lift_spec hx hz _).1,(lift_spec hx hw _).1] at g
  nlinarith [t.trans_le g]

lemma unique (hx : r.admissible j p X) (h₀ : 0 < prec r.a) (hp : 2*prec r.a < r.a.η)
    (pr : Predictions r j p X) : UniqueLift (entries r j p X) := by
  intro i x y a b
  obtain ⟨Q,hQ,h⟩ := Finset.mem_biUnion.mp a
  obtain ⟨T,_,t⟩ := Finset.mem_biUnion.mp b
  obtain ⟨⟨l,z⟩,hz,hz'⟩ := Finset.mem_image.mp h
  obtain ⟨⟨m,w⟩,hw,hw'⟩ := Finset.mem_image.mp t
  obtain ⟨e,rfl⟩ := Prod.mk.inj hz'
  obtain ⟨f,rfl⟩ := Prod.mk.inj hw'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Encodable.encode_injective (e.trans f.symm))
  have a := hz
  have b := hw
  unfold candidates at hz hw
  dsimp only at hz hw
  split at hz <;> rename_i hs
  · rw [ite_eq_left hs] at hw
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,hf⟩ := Finset.mem_image.mp hw
    obtain ⟨hx',rfl⟩ := Prod.mk.inj he
    obtain ⟨hy',rfl⟩ := Prod.mk.inj hf
    exact unique_small hx h₀ hp a b (hx'.trans hy'.symm)
  rw [ite_eq_right hs] at hw
  obtain ⟨x,hx',he⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy',hf⟩ := Finset.mem_image.mp hw
  obtain ⟨ex,rfl⟩ := Prod.mk.inj he
  obtain ⟨ey,rfl⟩ := Prod.mk.inj hf
  have xD := (Finset.mem_filter.mp hx').2.1
  have yD := (Finset.mem_filter.mp hy').2.1
  exact (prediction_ok pr ⟨hQ,le_of_not_gt hs⟩ ⟨_,xD⟩).1 xD yD (ex.trans ey.symm)

theorem atlas_ok (w : Window) :
    ∀ᶠ a in table w, a.Valid → ∀ r : Run, r.a = a → ∀ j p X,
      r.admissible j p X → AtlasOK r j p X := by
  filter_upwards [predictions w,fine_enough w one_pos one_pos] with a h h'
  intro v r hr j p X hx
  obtain ⟨h₀,h₁,h₂,_⟩ := h'
  have pr := h v r hr j p X hx
  subst a
  exact ⟨covers hx v.2.2.2.2.2.2.2.2.2.1 h₁ pr,unique hx h₀ h₂ pr⟩

end Orient.Concrete.Code
