import Order.StitchGeometry

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical ENNReal
namespace Orient.Swap.Str.Stitch
open Concrete

-- Keep the label and core indices distinct until after taking representatives.
-- Strict separation on these indices also rules out losses in the image count.
private lemma indexed_separation {b : Period} {η : ℝ} {V : Finset Lattice}
    {Y : Patch} {D X : Cloud} (pos : 0 < η)
    (eq : X = wrappedSites b Y V ∪ End.down b D) :
    X.card = V.card + D.card ∧ separated b η X ↔
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → η < sepDist b (b.wrap (Y v)) (b.wrap (Y w))) ∧
      (∀ v ∈ V, ∀ d ∈ D, η < sepDist b (b.wrap (Y v)) (b.wrap d.1)) ∧
      (∀ c ∈ D, ∀ d ∈ D, c ≠ d → η < sepDist b (b.wrap c.1) (b.wrap d.1)) := by
  let f := Sum.elim (fun v => (b.wrap (Y v),(∅ : Bits))) (End.rep b)
  have image_eq : X = (V.disjSum D).image f := by
    ext u
    simp only [eq, wrapped_labels, End.down_rep, mem_union, mem_image, Sum.exists,
      inl_mem_disjSum, inr_mem_disjSum, f, Sum.elim_inl, Sum.elim_inr]
  have pair : X.card = V.card + D.card ∧ separated b η X ↔
      ∀ i ∈ V.disjSum D, ∀ k ∈ V.disjSum D, i ≠ k → η < sepDist b (f i).1 (f k).1 := by
    rw [image_eq, ← card_disjSum, card_image_iff]
    constructor
    · rintro ⟨inj, sep⟩ i hi k hk ne
      exact sep _ (mem_image_of_mem f hi) _ (mem_image_of_mem f hk) (fun h => ne (inj hi hk h))
    intro h
    constructor
    · intro i hi k hk e
      by_contra ne
      have d := h i hi k hk ne
      rw [e, b.sep_self] at d
      exact d.not_ge pos.le
    intro u hu v hv ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    exact h i hi k hk (fun e => ne (congrArg f e))
  rw [pair]
  constructor
  · intro h
    exact ⟨fun v hv w hw ne => h (.inl v) (inl_mem_disjSum.mpr hv) (.inl w)
        (inl_mem_disjSum.mpr hw) (fun e => ne (Sum.inl.inj e)),
      fun v hv d hd => h (.inl v) (inl_mem_disjSum.mpr hv) (.inr d)
        (inr_mem_disjSum.mpr hd) (by simp),
      fun c hc d hd ne => h (.inr c) (inr_mem_disjSum.mpr hc) (.inr d)
        (inr_mem_disjSum.mpr hd) (fun e => ne (Sum.inr.inj e))⟩
  rintro ⟨sites, mixed, core⟩ (v|c) hi (w|d) hk ne <;>
    simp only [inl_mem_disjSum, inr_mem_disjSum] at hi hk
  · exact sites v hi w hk (fun e => ne (by rw [e]))
  · exact mixed v hi d hk
  · rw [b.sep_symm]
    exact mixed w hk c hi
  exact core c hi d hk (fun e => ne (by rw [e]))

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {x y : Seam} {Z : Patch} (s : Stitch a U j p q ν x y Z)
include s

private lemma width_gt : a.η < End.width a j := by
  unfold End.width
  linarith only [s.η, mul_le_mul_of_nonneg_left s.hr s.η.le]

private lemma short_distance {b d : Plane}
    (hb : ‖b-centre (a.R j) p ν‖ ≤ 9*End.length (run a U) j)
    (hd : ‖d-centre (a.R j) p ν‖ ≤ 9*End.length (run a U) j) :
    sepDist q (q.wrap b) (q.wrap d) = ‖b-d‖ := by
  rw [q.sep_wrap, q.sep_symm]
  apply Rec.short_sep
  rw [norm_sub_rev] at hd
  linarith only [hb, hd, s.long_q, s.lp, norm_sub_le_norm_sub_add_norm_sub b (centre (a.R j) p ν) d]

-- The prescribed core and every site of the original annulus are short
-- lifts for q. Transfer their distances before changing the annular field.
private lemma prescribed_distances :
    let Y := seamField (run a U) j p ν x
    (∀ v ∈ Ring (a.R j), ∀ d ∈ x.core, a.η < sepDist q (q.wrap (Y v)) (q.wrap d.1)) ∧
    (∀ c ∈ x.core, ∀ d ∈ x.core, c ≠ d → a.η < sepDist q (q.wrap c.1) (q.wrap d.1)) := by
  intro Y
  have count : x.physical.card = (supplied (a.R j) x.oldCore x.periodic).card + x.core.card :=
    s.source.1.2.2.2.2.1
  rw [s.coreFlag, s.fixed] at count
  have sep : separated p a.η x.physical := fun _ hu _ hv =>
    (End.prescribed s.source s.fixed).1 _ (mem_union_right _ hu) _ (mem_union_right _ hv)
  obtain ⟨_, mixed, core⟩ := (indexed_separation s.η s.prescribed).mp ⟨count, sep⟩
  have bound (d) (hd : d ∈ x.core) := (s.core s.source (mem_image_of_mem Prod.fst hd)).1
  constructor
  · intro v hv d hd
    have mem : v ∈ supplied (a.R j) x.oldCore x.periodic := by rwa [s.coreFlag, s.fixed]
    have h := mixed v hv d hd
    rw [p.sep_wrap] at h
    rw [s.short_distance (s.near_centre s.source mem (annulus_mem.mp hv).2.le) (bound d hd)]
    exact h.trans_le (p.sep_le_norm _ _)
  intro c hc d hd ne
  have h := core c hc d hd ne
  rw [p.sep_wrap] at h
  rw [s.short_distance (bound c hc) (bound d hd)]
  exact h.trans_le (p.sep_le_norm _ _)

private lemma site_core {v : Lattice} (hv : v ∈ ringSet (a.R j)) {d : Plane × Bits}
    (hd : d ∈ x.core) :
    a.η < sepDist q (q.wrap (placed (run a U) j p ν Z v)) (q.wrap d.1) := by
  rcases lt_or_ge (rad v) (2*a.R j) with inner|outer
  · rw [s.from_source inner]
    have lo := (mem_filter.mp hv).2.1.resolve_left (by decide)
    exact s.prescribed_distances.1 v (annulus_mem.mpr ⟨lo, by omega⟩) d hd
  obtain ⟨near, high⟩ := s.core s.source (mem_image_of_mem Prod.fst hd)
  refine s.width_gt.trans_le (s.far_q near (s.bound hv) ?_)
  have low := s.low' hv (by exact_mod_cast outer : (2:ℝ)*a.R j ≤ rad v)
  linarith only [high, low, s.lp, s.bounds.2]

-- Common buffer for widely separated labels and for the outer bit views.
private lemma outer_far {v : Lattice} (hv : v ∈ ringSet (a.R j)) (hi : 19*a.R j ≤ 4*rad v)
    {b : Plane} (near : ‖b-centre (a.R j) p ν‖ ≤ 9*End.length (run a U) j)
    (high : End.coord a j p ν b ≤ (4.5+0.002)*End.length (run a U) j) :
    End.width a j ≤ sepDist q (q.wrap (placed (run a U) j p ν Z v)) (q.wrap b) := by
  apply s.far_q near (s.bound hv)
  have h : (19:ℝ)*a.R j ≤ 4*rad v := by exact_mod_cast hi
  have low := s.low' hv (t := 4.75) (by linarith only [h])
  linarith only [high, low, s.lp, s.bounds.2]

private lemma ordered_sites (ref : End.referenceSeam (run a U) j p q ν)
    {v w : Lattice} (hv : v ∈ ringSet (a.R j)) (hw : w ∈ ringSet (a.R j))
    (ord : rad v ≤ rad w) (ne : w ≠ v) :
    let Y := placed (run a U) j p ν Z
    a.η < sepDist q (q.wrap (Y w)) (q.wrap (Y v)) := by
  dsimp only
  by_cases far : 9*a.R j ≤ 2*rad v
  · have count : y.physical.card = (supplied (a.R j) y.oldCore y.periodic).card + y.core.card :=
      s.exterior.1.2.2.2.2.1
    rw [s.periodic] at count
    have out := (indexed_separation s.η s.periodic_eq).mp
      ⟨count, (ref y s.exterior s.periodic).1⟩
    rw [s.from_end far, s.from_end (v := w) (by omega)]
    exact out.1 w (ring_outer hw) v (ring_outer hv) ne
  have inner : v ∈ Ring (a.R j) :=
    annulus_mem.mpr ⟨(mem_filter.mp hv).2.1.resolve_left (by decide), by omega⟩
  by_cases band : rad w < 5*a.R j
  · have mw : w ∈ Ring (a.R j) :=
      annulus_mem.mpr ⟨(mem_filter.mp hw).2.1.resolve_left (by decide), band⟩
    rw [s.short_distance (s.near mw) (s.near inner)]
    exact placed_separation s.toContext s.fit inner mw ne
  have h : (2:ℝ)*rad v ≤ 9*a.R j := by exact_mod_cast (le_of_not_ge far)
  exact s.width_gt.trans_le (s.outer_far hw (by omega) (s.near inner)
    (s.high' inner (t := 4.5) (by linarith only [h])))

private lemma joined_separation (ref : End.referenceSeam (run a U) j p q ν) :
    let X := joined (run a U) j p q ν x Z
    X.card = (ringSet (a.R j)).card + x.core.card ∧ separated q a.η X := by
  apply (indexed_separation s.η (joined_eq (run a U) j p q ν x Z)).mpr
  refine ⟨?_, fun _ hv _ hd => s.site_core hv hd, s.prescribed_distances.2⟩
  intro v hv w hw ne
  rcases le_total (rad w) (rad v) with ord|ord
  · exact s.ordered_sites ref hw hv ord ne
  rw [q.sep_symm]
  exact s.ordered_sites ref hv hw ord ne.symm

theorem old_sewing (ref : End.referenceSeam (run a U) j p q ν)
    (col : ∀ b ∈ x.core, ∀ k ∈ b.2, k ≤ a.topBit j) :
    let r := run a U
    let X := joined r j p q ν x Z
    sewing a j (r.spacing j) p ν true true X Z x.core ∧ r.sectorOK j q X := by
  intro r X
  obtain ⟨count, sep⟩ := s.joined_separation ref
  refine ⟨⟨s.fit.1, by simp, ?_, ?_, count, s.fit.2⟩, sep, ?_⟩
  · intro d hd
    refine inside_congr s.Rpos ?_ (s.source.1.2.2.1 _ hd)
    intro v hv
    have := boundary_iff.mp hv
    have := s.Rpos
    exact (s.from_source (v := v) (by omega)).symm
  · have tor : torus a j (r.spacing j) p ν = q :=
      torus_eq (r := r) (p := p) (ν := ν) s.ref s.angle_eq
    simp only [X, joined_eq, wrapped_labels, ↓reduceIte, tor]
    rfl
  intro u hu
  rw [show X = _ from joined_eq r j p q ν x Z, wrapped_labels, End.down_rep] at hu
  rcases mem_union.mp hu with m|m
  · obtain ⟨v, _, rfl⟩ := mem_image.mp m
    exact ⟨(q.wrap_spec _).1, by simp⟩
  obtain ⟨d, hd, rfl⟩ := mem_image.mp m
  exact ⟨(q.wrap_spec _).1, col d hd⟩

private lemma outer_agree {v : Lattice} (hv : v ∈ ringSet (a.R j)) (hi : 19*a.R j ≤ 4*rad v) :
    let r := run a U
    Agree q (q.wrap (placed r j p ν Z v)) (End.width a j/4)
      (joined r j p q ν x Z) y.physical := by
  intro r
  let root := q.wrap (placed r j p ν Z v)
  have exclude {b : Plane} (close : Close q root (End.width a j/4) (q.wrap b))
      (near : ‖b-centre (a.R j) p ν‖ ≤ 9*End.length r j)
      (high : End.coord a j p ν b ≤ (4.5+0.002)*End.length r j) : False := by
    obtain ⟨n, hn⟩ := close
    rw [add_sub_right_comm] at hn
    have far : End.width a j ≤ sepDist q root (q.wrap b) := s.outer_far hv hi near high
    rw [q.sep_symm] at far
    exact (show End.width a j/4 < End.width a j by linarith only [s.width_gt, s.η]).not_ge
      (far.trans ((q.sep_le _ _ n).trans hn))
  rw [joined_eq, s.periodic_eq, show r.a = a from rfl]
  intro u hu
  have off {e : Seam} (he : e ∈ r.seams j p ν) : u ∉ End.down q e.core := by
    intro m
    obtain ⟨d, hd, rfl⟩ := mem_image.mp m
    obtain ⟨near, high⟩ := s.core he (mem_image_of_mem Prod.fst hd)
    exact exclude hu near (high.trans (mul_le_mul_of_nonneg_right (by norm_num) s.lp.le))
  rw [mem_union, mem_union, or_iff_left (off s.source), or_iff_left (off s.exterior),
    wrapped_labels, wrapped_labels, mem_image, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have outer : 9*a.R j ≤ 2*rad w := by
      by_contra! low
      have ann : w ∈ Ring (a.R j) :=
        annulus_mem.mpr ⟨(mem_filter.mp hw).2.1.resolve_left (by decide), by omega⟩
      have h : (2:ℝ)*rad w < 9*a.R j := by exact_mod_cast low
      exact exclude hu (s.near ann) (s.high' ann (t := 4.5) (by linarith only [h]))
    exact ⟨w, ring_outer hw, Prod.ext (congrArg q.wrap (s.from_end outer).symm) rfl⟩
  rintro ⟨w, hw, rfl⟩
  have outer : 9*a.R j ≤ 2*rad w := by
    by_contra! low
    have mem : w ∈ supplied (a.R j) y.oldCore y.periodic := by rwa [s.periodic]
    have h : (2:ℝ)*rad w < 9*a.R j := by exact_mod_cast low
    exact exclude hu (s.near_centre s.exterior mem (by omega))
      (s.high s.exterior mem (t := 4.5) (by linarith only [h]))
  exact ⟨w, mem_filter.mpr ⟨(mem_filter.mp hw).1, Or.inr (by omega), Or.inl rfl⟩,
    Prod.ext (congrArg q.wrap (s.from_end outer)) rfl⟩

theorem outer_bits (ref : End.referenceSeam (run a U) j p q ν) (br : End.bitRange a j)
    {v : Lattice} (hv : v ∈ ringSet (a.R j)) (hi : 19*a.R j ≤ 4*rad v) :
    let r := run a U
    let X := joined r j p q ν x Z
    ∀ k ≤ a.topBit j, r.bit q X (q.wrap (placed r j p ν Z v),∅) k ≠ 0 := by
  intro r X k hk
  let z := q.wrap (placed r j p ν Z v)
  have mem : (z, ∅) ∈ y.physical := by
    rw [s.periodic_eq, wrapped_labels]
    exact mem_union_left _ (mem_image.mpr ⟨v, ring_outer hv,
      Prod.ext (congrArg q.wrap (s.from_end (v := v) (by omega)).symm) rfl⟩)
  have bits : r.bits j q y.physical y.physical ≠ 0 :=
    right_ne_zero_of_mul (ref y s.exterior s.periodic).2.2.1.ne'
  obtain ⟨pos, reach⟩ := s.bit_reach br hk
  have same : r.bit q X (z,∅) k = r.bit q y.physical (z,∅) k := by
    apply End.bit_local pos s.test.τ.1 br.1 (x := z) (y := z)
      (S := support q X) (T := support q y.physical)
    intro t ht
    exact (s.outer_agree hv hi).support_iff
      ⟨0, by rw [shift_zero, add_zero, add_sub_cancel_right]; exact ht.trans reach⟩
  exact same.trans_ne (prod_ne_zero_iff.mp (prod_ne_zero_iff.mp bits _ mem) k
    (mem_range.mpr (Nat.lt_succ_of_le hk)))

end Orient.Swap.Str.Stitch
