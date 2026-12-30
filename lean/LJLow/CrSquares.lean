import LJLow.CrCross

/-! # Lemma 11.6 through the reduction to one square -/

open MeasureTheory Filter Set Topology
namespace LJ.Low.Index
open LJ LowStatement SPair
variable {N R : ℕ} {m n ℓ M ρ : ℝ} {B S : Finset Site}
open Classical

/-- The cutoff here uses the actual position of the particle.
Only the interior label set is retained in the quadratic form. -/
noncomputable def interiorMotion (q : Plane) (M ρ : ℝ) (x u : Mob N) : Mob N :=
  fun i => if x i ∈ Sqi q M (15 * ρ) then u i else 0

private lemma partition {Q : Finset Plane} (hρ : 0 < ρ)
    (hQ : (Q : Set Plane).PairwiseDisjoint fun q => Sq q M) (x u : Mob N) :
    ∃ T : Finset (Fin N), (∀ i ∈ T, x i ∉ interiors Q M (16 * ρ)) ∧
    ∃ c : Fin N → Plane,
      (∀ i, remove T u i ≠ 0 → c i ∈ Q) ∧
      (∀ i, remove T u i ≠ 0 → ∀ j, remove T u j ≠ 0 → c i ≠ c j → ρ ≤ ‖x i - x j‖) ∧
      (∀ q ∈ Q, piece c q (remove T u) = interiorMotion q M ρ x u) := by
  let T := Finset.univ.filter fun i => x i ∉ interiors Q M (15 * ρ)
  have h : ∀ i, i ∉ T → ∃ q ∈ Q, x i ∈ Sqi q M (15 * ρ) := by
    intro i hi
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hi
    obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp hi
    exact ⟨q,hq,hx⟩
  choose! c hc hm using h
  have h1 : ∀ i, remove T u i ≠ 0 → i ∉ T := fun i hi hh => hi (by simp [remove,hh])
  have h2 : ∀ i, i ∉ T → x i ∈ Sq (c i) M := fun i hi =>
    Sqi_subset (by positivity) (hm _ hi)
  refine ⟨T,?_,c, fun i hi => hc i (h1 _ hi),?_,?_⟩
  · intro i hi he
    obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp he
    exact (Finset.mem_filter.mp hi).2 (mem_iUnion₂.mpr ⟨q,hq,Sqi_mono
      (show 15*ρ ≤ 16*ρ by linarith) hx⟩)
  · intro i hi j hj hij
    have h3 := hQ (hc _ (h1 _ hi)) (hc _ (h1 _ hj)) hij
    exact le_trans (by linarith : ρ ≤ 15 * ρ) (dist_Sqi (hm _ (h1 _ hi))
      (fun he => Set.disjoint_left.mp h3 he (h2 j (h1 _ hj))))
  · intro q hq
    funext i
    by_cases hi : i ∈ T
    · have hn : x i ∉ Sqi q M (15 * ρ) :=
        fun hh => (Finset.mem_filter.mp hi).2 (mem_iUnion₂.mpr ⟨q,hq,hh⟩)
      simp [piece,remove,interiorMotion,hi,hn]
    have he : x i ∈ Sqi q M (15 * ρ) ↔ q = c i := by
      refine ⟨fun h' => by_contra fun hn => ?_,fun h' => h' ▸ hm _ hi⟩
      exact Set.disjoint_left.mp (hQ hq (hc _ hi) hn) (Sqi_subset (by positivity) h') (h2 _ hi)
    simp only [piece,remove,interiorMotion,ite_eq_right hi,he]

theorem hessian_squares (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) {ε : ℝ} (he : 0 < ε) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ τ, 0 < τ → τ ≤ 1/100 →
    ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Cψ S ψ, WallCut ℓ Cψ S ψ →
    ∀ x ∈ confs (voronoiUnion ℓ S) S.card, Function.Injective (atTag (S := S) ℓ x) →
    ∀ G γ, P.K.Minorant G γ → ∀ (Q : Finset Plane) (M ρ : ℝ), d ≤ ρ →
    (Q : Set Plane).PairwiseDisjoint (fun q => Sq q M) →
    (∀ i, x i ∈ interiors Q M (19 * ρ) → ∀ j, i ≠ j → 8/10 * ℓ ≤ ‖x i - x j‖) →
      let ξ := crField θ₀ θ₁ ψ B ℓ τ R S
      fieldHess (frozenEnergy m n ℓ S) ξ x ≤
        (∑ q ∈ Q, frozenPairHess m n ℓ S x (interiorMotion q M ρ x (ξ x))) +
        ε * P.dB S x + C * energy P G (frY ℓ S x) (interiors Q M (19 * ρ))ᶜ := by
  obtain ⟨C,d,hC,hd,h⟩ := restrict_hessian P hn hm hl hR hB hr hs (half_pos he)
  obtain ⟨K,hK,hk⟩ := field_length P hn hm hl hR hB hr hs
  let e := ε / (2*(K+1))
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨r,hr',hsplit⟩ := split_squares hn hm hl he'
  refine ⟨C,max d r,hC,lt_max_of_lt_right hr',?_⟩
  intro τ ht ht' θ₀ θ₁ hθ Cψ S ψ hw x hx hi G γ hg Q M ρ hρ hQ hsep
  let ξ := crField θ₀ θ₁ ψ B ℓ τ R S x
  have hrρ := (max_le_iff.mp hρ).2
  obtain ⟨T,hT,c,hc,hsep',hp⟩ := partition (hr'.trans_le hrρ) hQ x ξ
  have h1 := h τ ht ht' _ _ hθ _ _ _ hw x hx hi G γ hg Q M ρ (max_le_iff.mp hρ).1 hsep T hT
  have hi' := mobile_inj hi
  have h2 : IsolatedMotion ℓ x (remove T ξ) := fun i hui =>
    isolated_field (S := S) (ψ := ψ) (B := B) (θ₀ := θ₀) (θ₁ := θ₁) (τ := τ) (R := R) hi' i
      (fun hz => hui (by change ξ i = 0 at hz; simp [remove,hz]))
  have h3 := hsplit S _ x _ Q c h2 hc (fun i hi j hj hne => hrρ.trans (hsep' i hi j hj hne))
  rw [Finset.sum_congr rfl (fun q hq => congrArg (frozenPairHess m n ℓ S x) (hp q hq))] at h3
  have h4 : P.dB S x = frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S := by
    unfold SPair.dB; rw [Fintype.card_fin,sub_self,mul_zero,sub_zero]; rfl
  have h5 : sqLength (remove T ξ) ≤ K * P.dB S x := by
    rw [h4]
    refine le_trans ?_ (hk τ ht ht' _ _ hθ _ _ _ hw x hi)
    exact Finset.sum_le_sum fun i _ => by change ‖remove T ξ i‖ ^ 2 ≤ ‖ξ i‖ ^ 2
                                          unfold remove; split <;> simp
  have h6 : e * K ≤ ε/2 := by
    unfold e
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h7 : 0 ≤ P.dB S x := by
    have hh := (energy_nonneg _ _ _ _).trans (energy_total P hn hm hl hi hg).2
    linarith
  dsimp only at h1
  rw [frozenHess_pairs hn hm hl hx hi' (remove T ξ)] at h1
  refine h1.trans ?_
  change _ ≤ (∑ q ∈ Q, frozenPairHess m n ℓ S x (interiorMotion q M ρ x ξ)) + _ + _
  linarith only [h3,mul_le_mul_of_nonneg_left h5 he'.le,mul_le_mul_of_nonneg_right h6 h7]

end LJ.Low.Index
