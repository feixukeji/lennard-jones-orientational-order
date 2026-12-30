import Orient.Thin.Tensor

open Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical
namespace Orient.Thin.Cluster

private lemma external_reserve (w : Window) (β : ℝ) (p : Period) {k : ℕ}
    (z : Args k) (U : Finset (Fin k)) (i : Fin k) (hi : i ∉ U) (y : Plane) :
    external w β p z U y * pair w.m w.n (β-7) p (z i-y) =
      external w 7 p z U y * external w (β-7) p z (insert i U) y := by
  have hpair (x : Plane) : pair w.m w.n β p x =
      pair w.m w.n 7 p x * pair w.m w.n (β-7) p x := by
    unfold pair
    split
    · rw [zero_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [external,hpair,Finset.prod_mul_distrib,Finset.prod_insert hi]
  ac_rfl

-- A finite set of strict separations leaves room to include the endpoint d = 2η.
private lemma sector_enlarge {p : Period} {k : ℕ} {z : Args k} {η t : ℝ}
    (hz : z ∈ sectorSet η p k) (ht : η < t) :
    ∃ r : ℝ, η < r ∧ r ≤ t ∧ z ∈ sectorSet r p k := by
  have hs : ∀ᶠ r in 𝓝[>] η, z ∈ sectorSet r p k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    filter_upwards [Ioo_mem_nhdsGT (hz i j hij)] with r hr
    exact fun _ => hr.2
  have ht' : ∀ᶠ r in 𝓝[>] η, η < r ∧ r ≤ t := Ioc_mem_nhdsGT ht
  obtain ⟨r,⟨hr,hrt⟩,hzr⟩ := (ht'.and hs).exists
  exact ⟨r,hr,hrt,hzr⟩

theorem reserve_near (w : Window) {M : ℝ} (hM : 0 < M) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p : Period), 4 < p.L → ∀ β : ℝ, 8 ≤ β →
    ∀ {k : ℕ} (z : Args k) (U : Finset (Fin k)) (i : Fin k), i ∉ U →
    z ∈ sectorSet η p k → ∀ y ∈ p.domain, d p (z i) y ≤ 2*η →
      external w β p z U y * pair w.m w.n (β-7) p (z i-y) ≤ A * Real.exp (-M*β) := by
  have hn : 2 < w.n := by linarith [w.hn]
  obtain ⟨D,hD,hV,_⟩ := V_bounds hn w.hm
  obtain ⟨K,hK,hpack⟩ := packing_field hn
  obtain ⟨t,ht,ht',hfield⟩ := strong_field w M
  refine ⟨t/2,by positivity,fun η hη hηt => ?_⟩
  let B := D * (K/η^4)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨Real.exp (7*(B+M)),Real.one_le_exp (by positivity),?_⟩
  intro p hp β hβ k z U i hi hz y hy hd
  rw [external_reserve w β p z U i hi y]
  let X := (insert i U).image (p.fold ∘ z)
  by_cases he : y ∈ X
  · rw [external_collision w (β-7) he,mul_zero]; positivity
  have hu : y ∉ U.image (p.fold ∘ z) :=
    fun h => he (Finset.image_subset_image (Finset.subset_insert i U) h)
  have hinj := (separated_nearby hη hz).self_of_nhds
  have hlow : -B ≤ wx w.m w.n (p.lift (labelled p z U)) y := by
    have hs := lift_spaced (by linarith : η ≤ p.L) (labelled p z U) fun a ha b hb hab =>
      (hard_sep hη (hard_labels hη hz U) a ha.1 b hb.1 hab).le
    have hb := hpack hη (by linarith) hs y
    refine le_trans ?_ (Exp.inter_ge hn w.hm hV (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb))
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hb) hD.le)
  have hnear : M ≤ wx w.m w.n (p.lift (labelled p z (insert i U))) y := by
    obtain ⟨r,hr,hrt,hzr⟩ := sector_enlarge hz (by linarith : η < t)
    have hX : OnTorus p X :=
      (labels_dom p z).mono (Finset.image_subset_image (Finset.subset_univ _))
    have hr0 := hη.trans hr
    refine hfield hr0 hrt hp hX (hard_labels hr0 hzr (insert i U)) y hy he
      ⟨(p.fold ∘ z) i,Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),?_⟩
    rw [Function.comp_apply,d_symm,d_fold]
    linarith
  rw [external_eq w 7 hp hinj hy hu,external_eq w (β-7) hp hinj hy he,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hnear (by linarith : 0 ≤ β-7)]

end Orient.Thin.Cluster
