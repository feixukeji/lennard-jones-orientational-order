import LJLow.CrRows

/-! # From a low-energy patch to the uncut field -/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu lat rot6 cross)

variable {m n ℓ τ : ℝ} {R N : ℕ} {S : Finset Site} {x : Mob N} {i : Fin N}

/-- A patch consisting of mobile labels on which both cutoffs are one. -/
def FullPatch (ℓ τ : ℝ) (R : ℕ) (S : Finset Site) (x : Mob N) (i : Fin N) : Prop :=
  ∃ φ : Site → Fin N, φ 0 = i ∧
    IsPattern ℓ τ R (frozenConf ℓ S x) (x i) (x ∘ φ) ∧
    (∀ v ∈ patSet R, ∀ z ∈ frozenConf ℓ S x, z ≠ x (φ v) → 0.9 * ℓ ≤ ‖z - x (φ v)‖) ∧
    (∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R →
      |‖x (φ (v + eu k)) - x (φ v)‖ ^ 2 / ℓ ^ 2 - 1| ≤ τ)

lemma mem_pat_Bx {v : Site} (hv : v ∈ patSet R) : Bx R v := by
  have h := mem_patSet_iff.mp hv
  unfold hexLen at h
  exact (max_le_iff.mp (max_le_iff.mp h).1)

private lemma edge_of_fit {g : Plane} {z : Plane} {f : Site → Plane}
    (ha : ∀ v ∈ patSet R, ‖f v - (z + lat g v)‖ ≤ ℓ / 1000)
    {v : Site} (hv : v ∈ patSet R) (k : Fin 6) (hk : v + eu k ∈ patSet R) :
    ‖f (v + eu k) - f v - lat g (eu k)‖ ≤ ℓ / 500 := by
  have h := norm_sub_le (f (v + eu k) - (z + lat g (v + eu k))) (f v - (z + lat g v))
  refine le_trans (le_of_eq ?_) (h.trans (by linarith [ha _ hk, ha _ hv]))
  rw [lat_add]
  congr 1
  abel

private lemma edge_fit_sq (hl : 0 < ℓ) {u w : Plane} (hw : ‖w‖ = ℓ) (he : ‖u - w‖ ≤ ℓ / 500) :
    |‖u‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1/50 := by
  have h1 := (abs_norm_sub_norm_le u w).trans he
  rw [hw, abs_le] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (show ‖u‖ ≤ 501/500 * ℓ by linarith) 2
  have h3 := pow_le_pow_left₀ (by positivity) (show 499/500 * ℓ ≤ ‖u‖ by linarith) 2
  rw [abs_le, le_sub_iff_add_le, le_div_iff₀ (by positivity), sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  constructor <;> linarith [sq_nonneg ℓ]

private lemma fit_angle (hl : 0 < ℓ) {u v w : Plane} (hw : ‖w‖ = ℓ)
    (hu : ‖u - w‖ ≤ ℓ / 500) (hv : ‖v - rot6 w‖ ≤ ℓ / 500) : 0 < cross u v := by
  have h1 : ‖v - rot6 u‖ ≤ ℓ / 250 := by
    have h := norm_sub_le_norm_sub_add_norm_sub v (rot6 w) (rot6 u)
    rw [← map_sub, rot6.norm_map, norm_sub_rev w u] at h
    linarith
  have h2 : ℓ / 2 ≤ ‖u‖ := by
    have := norm_le_norm_sub_add w u
    rw [norm_sub_rev w u] at this
    linarith
  have he : cross u (rot6 u) = Real.sqrt 3 / 2 * ‖u‖ ^ 2 := by
    rw [Local.cross, Local.rot6_apply0, Local.rot6_apply1, Local.norm_sq_coord]; ring
  have h3 := (abs_le.mp ((Local.abs_cross_le u (v - rot6 u)).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))).1
  have h4 := Local.cross_add_right u (v - rot6 u) (rot6 u)
  rw [sub_add_cancel, he] at h4
  have h5 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖u‖)]

lemma fit_full (P : SPair m n ℓ) (hl : 0 < ℓ) (ht : 0 < τ) (R : ℕ) :
    ∃ r e : ℝ, 4 * ℓ ≤ r ∧ 0 < e ∧ ∀ S : Finset Site, ∀ N (x : Mob N),
      (frzSys ℓ S N).Inj x → ∀ i : Fin N, Metric.closedBall (x i) r ⊆ voronoiUnion ℓ S →
      (∀ j, ‖x j - x i‖ ≤ r → HexS ℓ (1 / 50) (frozenConf ℓ S x) (x j)) →
      (∀ j k, j ≠ k → ‖x j - x i‖ ≤ r → ‖x k - x i‖ ≤ r → P.w (x j - x k) ≤ e) →
      FullPatch ℓ τ R S x i := by
  obtain ⟨r₀,e₀,_,he₀,hs⟩ := Sys.exists_patch P hl R
  obtain ⟨c,hc,hq⟩ := P.quad
  let r := max (4 * ℓ + (R + (R : ℝ)) * ℓ) r₀
  have hr : 4 * ℓ + (R + (R : ℝ)) * ℓ ≤ r := le_max_left _ _
  have hr' : r₀ ≤ r := le_max_right _ _
  refine ⟨r,min e₀ (c * τ ^ 2), by linarith [show 0 ≤ (R + (R:ℝ)) * ℓ by positivity],
    lt_min he₀ (by positivity), ?_⟩
  intro S N x hi i hd hex he
  have ho : ∀ j, (frzSys ℓ S N).pt x j ∈ voronoiUnion ℓ S →
      ∃ k, j = Sum.inl (k,0) := by
    rintro (⟨k,p⟩ | p) hp
    · exact ⟨k,by rw [Subsingleton.elim p 0]⟩
    · exact absurd (site_voronoiUnion hl S hp) p.2
  have hy : range ((frzSys ℓ S N).pt x) = frozenConf ℓ S x := by
    rw [Sys.range_unique, ← tag_range]; rfl
  obtain ⟨g,hg,φ,h0,hφ⟩ := hs hi ho i ((Metric.closedBall_subset_closedBall hr').trans hd)
    (fun j hj => by rw [hy]; exact hex j (hj.trans hr'))
    (fun j k hjk hj hk => (he j k hjk (hj.trans hr') (hk.trans hr')).trans (min_le_left _ _))
  have ha := fun v (hv : v ∈ patSet R) => hφ v (mem_pat_Bx hv)
  have hnear : ∀ v ∈ patSet R, ‖x (φ v) - x i‖ ≤ r := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_pat_Bx hv
    have h3 : |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ R + (R:ℝ) :=
      add_le_add (by exact_mod_cast h1) (by exact_mod_cast h2)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (x (φ v)) (x i + lat g v) (x i)
    rw [add_sub_cancel_left] at h4
    have h5 := norm_lat_le g v
    rw [hg] at h5
    linarith [ha v hv, mul_le_mul_of_nonneg_right h3 hl.le]
  have hinj : InjOn (x ∘ φ) (patSet R) := by
    intro v hv w hw heq
    obtain ⟨Q,hQ⟩ := lat_isometry hl hg
    by_contra hne
    have h1 := norm_sub_le (x (φ w) - (x i + lat g w)) (x (φ v) - (x i + lat g v))
    have h2 := ha v hv
    change x (φ v) = x (φ w) at heq
    rw [heq, sub_sub_sub_cancel_left, add_sub_add_left_eq_sub,
      hQ, hQ, ← map_sub, Q.norm_map, ← triPoint_sub'] at h1
    rw [heq] at h2
    rw [← hQ w, ← hQ v] at h1
    linarith [ha w hw, norm_triPoint_pos hl (sub_ne_zero.mpr hne)]
  have hsep : ∀ v ∈ patSet R, ∀ z ∈ frozenConf ℓ S x, z ≠ x (φ v) → 0.9 * ℓ ≤ ‖z - x (φ v)‖ :=
    fun v hv z hz hne => by linarith [(hex _ (hnear v hv)).sep hl hz hne]
  have hnorm : ∀ k, ‖lat g (eu k)‖ = ℓ := fun k => by rw [Local.lat_eu, Local.norm_rp, hg]
  have hb : ∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R →
      |‖x (φ (v + eu k)) - x (φ v)‖ ^ 2 / ℓ ^ 2 - 1| ≤ τ := by
    intro v hv k hk
    have hne : φ (v + eu k) ≠ φ v := by
      intro hh
      have heq := hinj hk hv (congrArg x hh)
      have ez : eu k = 0 := add_left_cancel (heq.trans (add_zero v).symm)
      have := hnorm k
      rw [ez, lat_zero', norm_zero] at this
      linarith
    have h1 := edge_fit_sq hl (hnorm k) (edge_of_fit (f := x ∘ φ) ha hv k hk)
    have h2 := (hq _ h1).trans ((he _ _ hne (hnear _ hk) (hnear _ hv)).trans (min_le_right _ _))
    have h3 := le_of_mul_le_mul_left h2 hc
    exact abs_le_of_sq_le_sq h3 ht.le
  refine ⟨φ,h0,⟨by simp [h0],fun v _ => Or.inl ⟨φ v,rfl⟩,hinj,
    fun v hv k hk => (hb v hv k hk).trans_lt (by linarith),?_,?_⟩,hsep,hb⟩
  · intro v hv k hk hk'
    refine fit_angle hl (hnorm k) (edge_of_fit (f := x ∘ φ) ha hv k hk) ?_
    rw [← lat_rot60, rot60_eu]
    exact edge_of_fit (f := x ∘ φ) ha hv _ hk'
  · intro v hv z hz hne
    exact lt_of_lt_of_le (by linarith : 8 / 10 * ℓ < 0.9 * ℓ) (hsep v hv z hz hne)

end LJ.Low
