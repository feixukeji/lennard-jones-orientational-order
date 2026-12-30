import Orient.Swap.Loc.Range

/-! Transport a nonzero old summand to a cloud agreeing near the centre. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {p : Period} {z t : Plane} {X Y A : Cloud} {a : Params} {i : ℕ}
  {l : ℕ → ℝ} {f F : Patch}

lemma Close.mono {x : Plane} {c d : ℝ} (hx : Close p z c x) (h : c ≤ d) :
    Close p z d x := hx.imp fun _ g => g.trans h

lemma close_zero {x : Plane} {d : ℝ} (h : ‖x-z‖ ≤ d) : Close p z d x :=
  ⟨0,by rwa [shift_zero,add_zero]⟩

lemma embedded_local {V : Finset Lattice} {d : ℝ} (ag : Agree p z d X Y)
    (near : ∀ v ∈ V, ‖F v-z‖ ≤ d)
    (emb : embedded V F (support p X)) : embedded V F (support p Y) := by
  intro b hb
  refine ⟨?_,(emb _ hb).2⟩
  rintro u ⟨hu,hc⟩
  have sub : ({F b.1,F (b.1+eu b.2),F (b.1+eu (b.2+1))} : Set Plane) ⊆
      Metric.closedBall z d := by
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp hb
    have mem (v) (hv : v ∈ V) : F v ∈ Metric.closedBall z d :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact near _ hv)
    exact insert_subset (mem _ (Finset.mem_product.mp h).1)
      (insert_subset (mem _ h₁) (singleton_subset_iff.mpr (mem _ h₂)))
  have he := Metric.mem_closedBall.mp (convexHull_min sub (convex_closedBall z d) hc)
  rw [dist_eq_norm] at he
  exact (emb _ hb).1 ⟨(ag.support_iff (close_zero he)).mpr hu,hc⟩

lemma clients (s : TestScale a) (hr : 1 ≤ (a.R i:ℝ)) (hl : l i ∈ Ioc (0:ℝ) (K₀ a))
    (ag : Agree p z (reach a i) X Y) (ht : ‖z-t‖ ≤ 2*a.R i) :
    (∏ x ∈ X, (1-cap (a.cz*a.R i) ‖liftAt p z x.1-t‖ *
      trigger a (l i) i (support p X) x)) =
    (∏ x ∈ Y, (1-cap (a.cz*a.R i) ‖liftAt p z x.1-t‖ *
      trigger a (l i) i (support p Y) x)) := by
  obtain ⟨h₁,h₂⟩ := reach_ge hr hl
  have cp := s.cz.1
  have rp := zero_lt_one.trans_le hr
  have near (x : Plane × Bits) (g : cap (a.cz*a.R i) ‖liftAt p z x.1-t‖ ≠ 0) :
      Close p z (reach a i-2*l i) x.1 := by
    apply close_lift
    have b := cap_support (by positivity) g
    rw [norm_sub_rev] at ht
    unfold reach
    linarith [mul_le_of_le_one_left rp.le s.cz.2,
      norm_sub_le_norm_sub_add_norm_sub (liftAt p z x.1) t z]
  have eq (x : Plane × Bits) (g : cap (a.cz*a.R i) ‖liftAt p z x.1-t‖ ≠ 0) :=
    ag x ((near _ g).mono (sub_le_self _ (by linarith [hl.1])))
  apply Finset.prod_congr_of_eq_on_inter
  · intro x hx out
    have h := not_ne_iff.mp (fun g => out ((eq _ g).mp hx))
    rw [h,zero_mul,sub_zero]
  · intro x hx out
    have h := not_ne_iff.mp (fun g => out ((eq _ g).mpr hx))
    rw [h,zero_mul,sub_zero]
  intro x _ _
  by_cases h : cap (a.cz*a.R i) ‖liftAt p z x.1-t‖ = 0
  · rw [h,zero_mul,zero_mul]
  have tg : trigger a (l i) i (support p X) x = trigger a (l i) i (support p Y) x :=
    trigger_eq hl.1 s.τ.1 s.τ.2 (ag.near (near _ h)) x.2
  rw [tg]

def chosen (a : Params) (i : ℕ) (p : Period) (z : Plane) (X A : Cloud) (f : Patch) :=
  {F | A ⊆ X ∧ F ∈ completions a i p (z,X \ A,f) A true}

lemma chosen_transfer (hr : 1 ≤ (a.R i:ℝ)) (hl : l i ∈ Ioc (0:ℝ) (K₀ a))
    (ag : Agree p z (reach a i) X Y) (sep : separated p a.η Y)
    (dom : ∀ x ∈ Y, x.1 ∈ p.domain)
    (near : ∀ v ∈ extend (patch (a.R i) true), ‖F v-z‖ ≤ reach a i-2*l i)
    (good : F ∈ chosen a i p z X A f) : F ∈ chosen a i p z Y A f := by
  obtain ⟨sub,g⟩ := good
  have xeq := Finset.sdiff_union_of_subset sub
  have hpos : 0 < a.R i := Nat.cast_pos.mp (zero_lt_one.trans_le hr)
  have near' (v) (hv : v ∈ extend (patch (a.R i) true)) : ‖F v-z‖ ≤ reach a i :=
    (near v hv).trans (sub_le_self _ (by linarith [hl.1]))
  have bound (v) (hv : v ∈ band a i) : ‖liftAt p z (f v)-z‖ ≤ reach a i := by
    change ‖liftAt p (z,X \ A,f).1 ((z,X \ A,f).2.2 v)-z‖ ≤ _
    rw [← g.2.2.2.2.2.1 _ hv]
    obtain ⟨lo,hi⟩ := hv
    exact near' _ (in_extended (in_patch (by omega) (by omega)))
  have common (x : Plane × Bits) (h : x.1 ∈ polygon a i p (z,X \ A,f)) : x ∈ X ↔ x ∈ Y := by
    refine ag x (close_lift (inside_radius (by omega : 0 < 5*a.R i) h.2 ?_))
    intro v hv
    have e := boundary_iff.mp hv
    exact bound _ ⟨e.ge,by omega⟩
  have sub' : A ⊆ Y := fun x hx => (common _ (g.2.2.2.1 x hx)).mp (sub hx)
  have yeq := Finset.sdiff_union_of_subset sub'
  obtain ⟨_,_,lab,ina,out,fix,assigned,_,pad,inj,emb,orient⟩ := g
  refine ⟨sub',?_,Finset.sdiff_disjoint,⟨lab.1,?_,lab.2.2⟩,ina,?_,fix,?_,by simp,pad,
    inj,?_,orient⟩
  · change separated p a.η (Y \ A ∪ A)
    rwa [yeq]
  · intro v hv
    obtain ⟨x,hx,e⟩ := lab.2.1 _ hv
    obtain ⟨mem,ne⟩ := Finset.mem_sdiff.mp hx
    exact ⟨x,Finset.mem_sdiff.mpr ⟨(ag x (close_lift (by rw [← e]; exact bound _ hv))).mp mem,
      ne⟩,e⟩
  · intro x hx
    obtain ⟨mem,ne⟩ := Finset.mem_sdiff.mp hx
    exact ⟨dom _ mem,fun bad => (out _ (Finset.mem_sdiff.mpr
      ⟨(common x bad).mpr mem,ne⟩)).2 bad⟩
  · intro v hv
    obtain ⟨x,hx,e,rest⟩ := assigned v hv
    change x ∈ X \ A ∪ A at hx
    rw [xeq] at hx
    refine ⟨x,?_,e,rest⟩
    change x ∈ Y \ A ∪ A
    rw [yeq]
    exact (ag _ (close_lift (e.symm ▸ near' _ hv))).mp hx
  change embedded _ _ (support p (X \ A ∪ A)) at emb
  change embedded _ _ (support p (Y \ A ∪ A))
  rw [xeq] at emb
  rw [yeq]
  exact embedded_local ag (fun v hv => near' v (in_extended hv)) emb

end Orient.Swap
