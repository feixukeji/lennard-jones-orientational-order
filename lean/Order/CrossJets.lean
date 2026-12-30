import Order.CrossJetsAffine
import Orient.Rec.Period

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

private lemma cut_congr {X : Cloud} {R : ℝ} {d : ℕ} {f g : Fun}
    (h : RelativeCut X R d f) (eq : f =ᶠ[𝓝 (id : Map)] g) : RelativeCut X R d g := by
  unfold RelativeCut
  rw [← eq.eq_of_nhds]
  exact ⟨h.1, h.2.congr eq⟩

private lemma constant_factor (e : ℕ) :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (c : ℝ) (g : Fun),
      c ∈ Icc (0:ℝ) 1 → RelativeCut X R e g → RelativeCut X R d (fun u => c*g u) := by
  obtain ⟨d, h⟩ := prod_jets e 1
  refine ⟨d, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2:ℝ)] with R prod hr
  intro X c g hc hg
  have const : RelativeCut X R e (fun _ => c) := by
    refine ⟨hc, (constant_jets X 8 c).weaken ?_⟩
    rw [abs_of_nonneg hc.1]
    exact le_mul_of_one_le_left hc.1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (one_le_pow₀ (le_add_of_nonneg_right (le_max_left _ _))))
  let f (i : Fin 2) : Fun := if i = 0 then fun _ => c else g
  have cuts (i : Fin 2) (_ : i ∈ Finset.univ) : RelativeCut X R e (f i) := by
    unfold f
    split
    · exact const
    exact hg
  have b := prod Finset.univ X f (by simpa using hr) cuts
  simpa [Fin.prod_univ_two, f] using b

private def pairCut (p : Period) (η : ℝ) (x y : Plane) : Fun :=
  fun u => step01 ((sepDist p x (u y)-η)/η)

private def partners (p : Period) (η : ℝ) (x : Plane) (C : Cloud) :=
  C.filter fun y => sepDist p x y.1 ≤ 3*η

section
variable {p : Period} {η : ℝ} {x y : Plane} {C : Cloud}

private lemma close_shift (pos : 0 < η) (near : sepDist p x y ≤ 3*η) :
    ∃ k, ‖y+p.shift k-x‖ < 4*η := by
  rw [p.sep_symm] at near
  obtain ⟨k, h⟩ := p.sep_approx (near.trans_lt (by linarith : 3*η < 4*η))
  exact ⟨k, by rwa [add_sub_right_comm]⟩

-- Every competing lift at a smaller distance would also be the centered lift.
private lemma short_distance (k : Lattice) (h : ‖y+p.shift k-x‖ ≤ p.L/8) :
    sepDist p x y = ‖y+p.shift k-x‖ := by
  rw [p.sep_symm]
  apply le_antisymm
  · rw [add_sub_right_comm]
    exact p.sep_le _ _ k
  by_contra! bad
  obtain ⟨i, hi⟩ := p.sep_approx bad
  rw [← add_sub_right_comm] at hi
  rw [← centered i (hi.le.trans h), centered k h] at hi
  exact lt_irrefl _ hi

private lemma pair_jets :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ 1 → η⁻¹ ≤ R →
      ∀ p : Period, 48*η ≤ p.L → ∀ x y : Plane, η < sepDist p x y →
      sepDist p x y ≤ 3*η → ∀ X, RelativeCut X R d (pairCut p η x y) := by
  obtain ⟨e, norm⟩ := affine_norm_jets 1
  obtain ⟨d, step⟩ := step_jets (e+1+1)
  refine ⟨d, ?_⟩
  filter_upwards [norm, step, eventually_ge_atTop (512:ℝ)] with R nr st hr
  intro η pos small inv p room x y sep near X
  obtain ⟨k, hk⟩ := close_shift pos near
  let A := p.shift k-x
  have shift (z : Plane) : A+z = z+p.shift k-x := by unfold A; abel
  have dist (z : Plane) (h : ‖A+z‖ ≤ p.L/8) : sepDist p x z = ‖A+z‖ := by
    rw [shift] at h ⊢
    exact short_distance k h
  rw [← shift] at hk
  have short : ‖A+y‖ < p.L/8 := by linarith
  have lo : (R^1)⁻¹ ≤ ‖A+y‖ := by
    rw [pow_one, ← dist y short.le]
    exact le_trans (by simpa using inv_anti₀ (inv_pos.mpr pos) inv) sep.le
  have hi : ‖A+y‖ ≤ R^1 := by rw [pow_one]; linarith
  have arg := (nr X A y lo hi).sub_div (b := η) (c := η) (e := 1) hr
    (by rw [abs_of_pos pos]; exact small.trans (one_le_pow₀ (by linarith)))
    (by rwa [abs_of_pos (inv_pos.mpr pos), pow_one])
  refine cut_congr (st X _ arg).1 ?_
  have cont : Continuous fun u : Map => ‖A+u y‖ :=
    (continuous_const.add (continuous_apply y)).norm
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds short)] with u hu
  change step01 ((‖A+u y‖-η)/η) = step01 ((sepDist p x (u y)-η)/η)
  rw [dist _ (le_of_lt hu)]

-- Discarding remote particles is a germ identity, so all derivatives
-- are preserved even when a distant nearest image is not unique.
private lemma row_germ (pos : 0 < η) (p : Period) (x : Plane) (C : Cloud) :
    (fun u => ∏ y ∈ partners p η x C, pairCut p η x y.1 u) =ᶠ[𝓝 (id : Map)]
      fun u => ∏ y ∈ C, pairCut p η x y.1 u := by
  have off : ∀ᶠ u in 𝓝 (id : Map), ∀ y ∈ C, y ∉ partners p η x C → pairCut p η x y.1 u = 1 := by
    refine C.eventually_all.mpr fun y hy => ?_
    have cont : Continuous fun u : Map => ‖u y.1-y.1‖ :=
      ((continuous_apply y.1).sub continuous_const).norm
    have near : ‖id y.1-y.1‖ < η := by simpa using pos
    filter_upwards [cont.continuousAt.eventually (gt_mem_nhds near)] with u hu hout
    have far : 3*η < sepDist p x y.1 :=
      lt_of_not_ge fun h => hout (Finset.mem_filter.mpr ⟨hy,h⟩)
    change ‖u y.1-y.1‖ < η at hu
    apply step_one
    rw [le_div_iff₀ pos]
    linarith only [hu, far, p.sep_triangle x (u y.1) y.1, p.sep_le_norm (u y.1) y.1]
  exact off.mono fun _ hu => Finset.prod_subset (Finset.filter_subset _ _) hu

private lemma partner_count {a : Params} {j : ℕ} (s : RefillScale a) (n : Numeric a)
    (v : a.Valid) (small : a.η ≤ 1) (room : 48*a.η ≤ p.L)
    (sep : separated p a.η C) (dom : ∀ y ∈ C, y.1 ∈ p.domain) (x : Plane) :
    (partners p a.η x C).card ≤ (a.R j)^3 := by
  let D := partners p a.η x C
  have sub : D ⊆ C := Finset.filter_subset _ _
  have hs : separated p a.η D := fun _ h _ g => sep _ (sub h) _ (sub g)
  have hd : ∀ y ∈ D, y.1 ∈ p.domain := fun _ h => dom _ (sub h)
  change D.card ≤ _
  rw [← Finset.card_image_of_injOn (up_inj (z := x) hd)]
  refine s.card n v (z := x) (up_sep hs x) ?_
  intro u hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
  have pos := v.2.2.1
  obtain ⟨k, hk⟩ := close_shift pos (Finset.mem_filter.mp hy).2
  change ‖liftAt p x y.1-x‖ ≤ _
  rw [centered k (by linarith)]
  linarith only [hk, small, one_le_mul_of_one_le_of_one_le (K_large a) (s.one n j)]

private lemma move_injective (pos : 0 < η) (sep : separated p η C) :
    ∀ᶠ u in 𝓝 (id : Map), Set.InjOn (fun y : Plane × Bits => (p.wrap (u y.1), y.2)) ↑C := by
  have near : ∀ᶠ u in 𝓝 (id : Map), ∀ y ∈ C, ∀ z ∈ C, y ≠ z →
      η < sepDist p (p.wrap (u y.1)) (p.wrap (u z.1)) := by
    refine C.eventually_all.mpr fun y hy => C.eventually_all.mpr fun z hz => ?_
    by_cases eq : y = z
    · exact .of_forall fun _ ne => (ne eq).elim
    exact (near_sep (sep y hy z hz eq)).mono fun _ h _ => h
  filter_upwards [near] with u hu
  intro y hy z hz eq
  by_contra ne
  have dist := hu y hy z hz ne
  rw [show p.wrap (u y.1) = p.wrap (u z.1) from congrArg Prod.fst eq, p.sep_self] at dist
  exact pos.not_ge dist.le

private lemma cross_germ {r : Run} {A : Cloud} (pos : 0 < r.a.η)
    (sep : separated p r.a.η C) (dom : ∀ x ∈ A, x.1 ∈ p.domain) :
    (fun u => hardFactor r.a.η p A * ∏ x ∈ A, ∏ y ∈ C, pairCut p r.a.η x.1 y.1 u)
      =ᶠ[𝓝 (id : Map)] fun u => r.crossFactor p (Run.move p u C) A := by
  filter_upwards [move_injective pos sep] with u inj
  unfold Run.crossFactor Run.move
  refine congrArg (hardFactor r.a.η p A * ·) (Finset.prod_congr rfl fun x hx => ?_)
  rw [Finset.prod_image inj]
  refine Finset.prod_congr rfl fun y _ => ?_
  have eq := p.sep_wrap x.1 (u y.1)
  rw [p.wrap_of_mem (dom x hx)] at eq
  simp only [pairCut, eq]

end

private lemma cross_scale (w : Window) (M : ℝ) :
    ∀ᶠ a in table w, M ≤ a.β ∧ a.η⁻¹ ≤ a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun η _ _ _ _ _ _ => .of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop η⁻¹] with β h k
  exact fun _ _ => ⟨h,k⟩

theorem cross_jets (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j,
      ∀ p : Period, a.radius j ≤ p.L → ∀ C A : Cloud,
      separated p a.η (C ∪ A) → Disjoint C A → (∀ x ∈ C ∪ A, x.1 ∈ p.domain) →
      A.card ≤ (a.R j)^3 → ∀ X : Cloud,
      RelativeCut X (a.R j) d (fun u => (run a U).crossFactor p (Run.move p u C) A) := by
  obtain ⟨d, pair⟩ := pair_jets
  obtain ⟨e, row⟩ := prod_jets d 3
  obtain ⟨k, rows⟩ := prod_jets e 3
  obtain ⟨D, scale⟩ := constant_factor k
  obtain ⟨M, hM⟩ := eventually_atTop.mp (pair.and (row.and (rows.and scale)))
  refine ⟨D, ?_⟩
  filter_upwards [cross_scale w M, local_scale w, refill_scale w] with a large sc s
  intro n v _ U j p hp C A sep dis dom card X
  have pos := v.2.2.1
  have small := sc.2.1
  have room : 48*a.η ≤ p.L := by
    have h := (period_bounds n sc hp).2.2.2.1
    linarith only [small, h, one_le_mul_of_one_le_of_one_le (K_large a) (s.one n j)]
  have cs : separated p a.η C := fun _ hx _ hy =>
    sep _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_left _ hy)
  have cd : ∀ y ∈ C, y.1 ∈ p.domain := fun _ hy => dom _ (Finset.mem_union_left _ hy)
  obtain ⟨point, line, block, mul⟩ := hM _ (large.1.trans (radius_ge n j))
  have one (x : Plane × Bits) (hx : x ∈ A) :
      RelativeCut X (a.R j) e (fun u => ∏ y ∈ C, pairCut p a.η x.1 y.1 u) := by
    refine cut_congr ?_ (row_germ pos p x.1 C)
    refine line (partners p a.η x.1 C) X (fun y => pairCut p a.η x.1 y.1) ?_ ?_
    · exact_mod_cast partner_count (j := j) s n v small room cs cd x.1
    intro y hy
    obtain ⟨mem, near⟩ := Finset.mem_filter.mp hy
    have ne : x ≠ y := fun eq => Finset.disjoint_left.mp dis mem (eq ▸ hx)
    exact point a.η pos small (large.2.trans (radius_ge n j)) p room x.1 y.1
      (sep x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ mem) ne) near X
  have all := block A X (fun x u => ∏ y ∈ C, pairCut p a.η x.1 y.1 u)
    (by exact_mod_cast card) one
  exact cut_congr (mul X _ _ (hard_range a.η p A) all)
    (cross_germ (r := run a U) pos cs fun _ hx => dom _ (Finset.mem_union_right _ hx))

end Orient.Swap.Jet
