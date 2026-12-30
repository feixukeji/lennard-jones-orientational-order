import LJLow.CrCount

/-! # Lemma 11.2(c). Local control by the sharp-pair energy

For an arbitrary subset of mobile labels we exhibit a finite set of
nearby directed bonds. Each bond can be selected only a bounded number
of times, since nonzero rows have separated centres.
-/

open Set Filter Topology
namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu)
variable {R N : ℕ} {B S : Finset Site} {m n ℓ τ : ℝ}

private def patchEdges (R : ℕ) : Finset (Site × Fin 6) :=
  (patSet R ×ˢ Finset.univ).filter fun p => p.1 + eu p.2 ∈ patSet R

private lemma mem_edges {p : Site × Fin 6} :
    p ∈ patchEdges R ↔ p.1 ∈ patSet R ∧ p.1 + eu p.2 ∈ patSet R := by
  simp [patchEdges]

private noncomputable def bond (Φ : Site → Plane) (p : Site × Fin 6) :=
  (Φ (p.1 + eu p.2), Φ p.1)

private noncomputable def strainAt (ℓ : ℝ) (Φ : Site → Plane) (p : Site × Fin 6) :=
  |‖(bond Φ p).1 - (bond Φ p).2‖ ^ 2 / ℓ ^ 2 - 1|

lemma charge_one (P : SPair m n ℓ) (hl : 0 < ℓ) (hR : 1 ≤ R) (hB : B.Nonempty)
    (hr : ∀ v ∈ B, rot60 v ∈ B) (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ d C : ℝ, 0 ≤ d ∧ 0 ≤ C ∧ ∀ τ, 0 < τ → τ ≤ 1/100 →
    ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Y z, patField θ₀ θ₁ B ℓ τ R Y z ≠ 0 →
      (∀ w ∈ Y, w ≠ z → 8/10 * ℓ ≤ ‖w - z‖) ∧
      ∃ p : Plane × Plane, (p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2) ∧
        ‖p.1 - z‖ ≤ d ∧ ‖p.2 - z‖ ≤ d ∧
        ‖patField θ₀ θ₁ B ℓ τ R Y z‖ ^ 2 ≤ C * P.w (p.1 - p.2) := by
  classical
  obtain ⟨d,hd,hp⟩ := patch_radius hl hR
  obtain ⟨K,hK,hu⟩ := pattern_displacement hR hB hr hs
  obtain ⟨c,hc,hq⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v, |‖v‖^2 / ℓ^2 - 1| ≤ 1/50 →
      c * (‖v‖^2 / ℓ^2 - 1)^2 ≤ P.w v := P.quad
  refine ⟨d,(K*ℓ)^2 / c,hd,by positivity,?_⟩
  intro τ ht ht' θ₀ θ₁ hθ Y z hnz
  unfold patField at hnz ⊢
  split_ifs at hnz ⊢ with hex
  swap
  · exact (hnz rfl).elim
  let Φ := hex.choose
  have hΦ : IsPattern ℓ τ R Y z Φ := hex.choose_spec
  have hne : (patchEdges R).Nonempty :=
    ⟨(0,0),mem_edges.mpr ⟨zero_mem_patSet _,by simpa using eu_mem_patSet hR 0⟩⟩
  obtain ⟨p,hp',hmax⟩ := (patchEdges R).exists_max_image (strainAt ℓ Φ) hne
  obtain ⟨hv,hv'⟩ := mem_edges.mp hp'
  have he : (bond Φ p).1 ≠ (bond Φ p).2 := by
    intro he
    have hz : eu p.2 = 0 := add_left_cancel ((hΦ.inj hv' hv he).trans (add_zero _).symm)
    exact (show ∀ k : Fin 6, eu k ≠ 0 by decide) _ hz
  have hf : strainAt ℓ Φ p ≤ 1/50 :=
    (hΦ.near _ hv _ hv').le.trans (by linarith)
  have hd' := hp τ ht ht' Y z Φ hΦ
  refine ⟨fun w hw hne => ?_, bond Φ p, ⟨hΦ.mem _ hv', hΦ.mem _ hv, he⟩, hd' _ hv', hd' _ hv, ?_⟩
  · simpa only [hΦ.zero] using
      (hΦ.sep 0 (zero_mem_patSet R) w hw (by rwa [hΦ.zero])).le
  have h1 := hu ℓ τ (strainAt ℓ Φ p) hl (abs_nonneg _) hf θ₀ θ₁ hθ Y z Φ hΦ (by
    intro v hv k hk
    have h := hmax (v,k) (mem_edges.mpr ⟨hv,hk⟩)
    unfold strainAt bond at h
    dsimp only at h
    have := mul_le_mul_of_nonneg_right h (sq_nonneg ℓ)
    rw [← abs_of_pos (by positivity : 0 < ℓ^2), ← abs_mul,
      abs_of_pos (by positivity : 0 < ℓ^2), sub_mul, div_mul_cancel₀ _ (by positivity),one_mul] at this
    exact this)
  have h2 : c * strainAt ℓ Φ p ^ 2 ≤ P.w ((bond Φ p).1 - (bond Φ p).2) := by
    unfold strainAt; rw [sq_abs]; exact hq _ hf
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (K*ℓ))]

theorem local_field_energy (P : SPair m n ℓ) (hl : 0 < ℓ) (hR : 1 ≤ R) (hB : B.Nonempty)
    (hr : ∀ v ∈ B, rot60 v ∈ B) (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ d C : ℝ, 0 ≤ d ∧ 0 ≤ C ∧ ∀ τ, 0 < τ → τ ≤ 1/100 →
    ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Cψ S ψ, WallCut ℓ Cψ S ψ → ∀ N (x : Mob N), Function.Injective x →
    ∀ T : Finset (Fin N), ∃ W : Finset (Plane × Plane),
      (∀ p ∈ W, (p.1 ∈ frozenConf ℓ S x ∧ p.2 ∈ frozenConf ℓ S x ∧ p.1 ≠ p.2) ∧
        ∃ i ∈ T, ‖p.1 - x i‖ ≤ d ∧ ‖p.2 - x i‖ ≤ d) ∧
      ∑ i ∈ T, ‖crField θ₀ θ₁ ψ B ℓ τ R S x i‖ ^ 2 ≤ C * ∑ p ∈ W, P.w (p.1 - p.2) := by
  classical
  obtain ⟨d,C,hd,hc,h⟩ := charge_one P hl hR hB hr hs
  obtain ⟨K,hK⟩ := sep_ball (show 0 < 8/10 * ℓ by positivity) d
  refine ⟨d,K*C,hd,by positivity,?_⟩
  intro τ ht ht' θ₀ θ₁ hθ Cψ S ψ hw N x hi T
  let f := patField θ₀ θ₁ B ℓ τ R (frozenConf ℓ S x)
  let A := T.filter (fun i => f (x i) ≠ 0)
  have ha : ∀ i ∈ A, _ := fun i hii => h τ ht ht' θ₀ θ₁ hθ _ _ (Finset.mem_filter.mp hii).2
  choose! q hq using fun i (hi : i ∈ A) => (ha i hi).2
  refine ⟨A.image q, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hq i hii).1,i,(Finset.mem_filter.mp hii).1,(hq i hii).2.1,(hq i hii).2.2.1⟩
  have hs' : Separated (8/10 * ℓ) x A := by
    intro i hii j hj hne
    exact (ha j hj).1 _ (Or.inl ⟨i,rfl⟩) (hi.ne hne)
  rw [← Finset.sum_subset (show A ⊆ T from Finset.filter_subset _ _) ?_]
  swap
  · intro i hii hn
    have he : f (x i) = 0 := by_contra fun hc => hn (Finset.mem_filter.mpr ⟨hii,hc⟩)
    change ‖ψ (x i) • f (x i)‖ ^ 2 = 0
    simp [he]
  rw [← Finset.sum_fiberwise_of_maps_to (g := q)
    (show ∀ i ∈ A, q i ∈ A.image q from fun i hi => Finset.mem_image_of_mem q hi) _, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hh : ((A.filter (fun i => q i = p)).card : ℝ) ≤ K := by
    exact_mod_cast hK _ x p.1 (fun i hi j hj => hs' i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      (fun i hi => by
        obtain ⟨ha,he⟩ := Finset.mem_filter.mp hi
        rw [norm_sub_rev, ← he]; exact (hq i ha).2.1)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
  have h0 := P.w_nonneg (sub_ne_zero.mpr (hq j hj).1.2.2)
  refine (Finset.sum_le_card_nsmul _ _ (C * P.w ((q j).1 - (q j).2)) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (mul_nonneg hc h0)
  · intro i hii
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hii
    obtain ⟨h1,h2⟩ := hw.mem (x i)
    rw [← he, crField, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h2) 2).trans (hq i ha).2.2.2

end LJ.Low
